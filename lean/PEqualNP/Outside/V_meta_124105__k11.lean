import PEqualNP.Defs
import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_124105__k11_aux

section Live

variable {α : Type} [DecidableEq α]

private def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

private def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

private theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

private theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

private theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

private theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

private abbrev W := BitVec 640

private def ops (x y : W) : List W := [x &&& y, x ||| y]

private abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

private def sep (x : W) : BitVec 320 := ((x >>> 320) &&& ~~~x).setWidth 320

private def cuts (ws : List W) : BitVec 320 := ws.foldr (fun w v => sep w ||| v) 0

private def allP : BitVec 320 := BitVec.allOnes 320

private def goal : W := (BitVec.allOnes 320) ++ (0 : BitVec 320)

private def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

private def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

private theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

private theorem pick_two {α : Type} {a b : α} {ws : List α}
    (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

private def differs (i : Fin 320) (w : W) : Prop :=
  w.getLsbD (320 + i.val) = true ∧ w.getLsbD i.val = false

private theorem ops_differs (i : Fin 320) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  rcases hz with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases a.getLsbD (320 + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (320 + i.val) <;> cases b.getLsbD i.val <;> simp

private theorem goal_differs : ∀ i : Fin 320, differs i goal := by intro i; unfold differs; revert i; decide +kernel

private theorem cuts_spec (ws : List W) (i : Fin 320) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < 640 := by omega
    simp [sep, i.isLt, differs, hi, Nat.add_comm]

private theorem cuts_full {k : ℕ} {ws : List W} (h : live basicOps goal k ws.toFinset) :
    cuts ws = allP := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 320)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

private theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp [basicOps, ops, BitVec.and_comm, BitVec.or_comm]

private def keepChoices {α : Type} (a b : α) (r : List α) : List (List α) :=
  [r, a :: r, b :: r, a :: b :: r]

private theorem recover_kept_map {ids rIds : List ℕ} {aId bId : ℕ} {f : ℕ → W}
    {needed : Finset W}
    (hp : ids.Perm (aId :: bId :: rIds)) (hn : (ids.map f).Nodup)
    (hs : (ids.map f).toFinset = insert (f aId) (insert (f bId) needed)) :
    ∃ kept ∈ keepChoices aId bId rIds, (kept.map f).Nodup ∧ (kept.map f).toFinset = needed := by
  have hpW : (ids.map f).Perm (f aId :: f bId :: rIds.map f) := hp.map f
  have habr := hpW.nodup_iff.mp hn
  have hbase : (ids.map f).toFinset = insert (f aId) (insert (f bId) (rIds.map f).toFinset) := by
    ext v
    simp [hpW.mem_iff]
  have henne : ∀ v, v ∈ rIds.map f ↔ v ∈ needed ∧ v ≠ f aId ∧ v ≠ f bId := by
    intro v
    have he : (v ∈ insert (f aId) (insert (f bId) (rIds.map f).toFinset)) ↔
        v ∈ insert (f aId) (insert (f bId) needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : f aId ∈ needed <;> by_cases hb : f bId ∈ needed
  · refine ⟨aId :: bId :: rIds, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨aId :: rIds, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨bId :: rIds, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨rIds, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

private theorem singleton_list {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) :
    ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def possible (w : List W) (z : W) : Bool :=
  z == 0 || z == BitVec.allOnes 640 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

private def bit (k : Fin 640) (z : W) : Bool := z[k.val]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 640) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

private theorem read_wire (w : List W) (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ w := by
  by_cases h : i < w.length
  · exact Or.inr (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt h)]

private theorem atom {ws : List W} {x : W} (hx : x = 0 ∨ x ∈ ws) : possible ws x := by
  rcases hx with rfl | hx
  · simp [possible]
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    exact .inr ⟨x, hx, .inl rfl⟩

private theorem pair {ws : List W} {x y : W} (hx : x = 0 ∨ x ∈ ws) (hy : y = 0 ∨ y ∈ ws) :
    possible ws (x &&& y) ∧ possible ws (x ||| y) := by
  rcases hx with rfl | hx
  · simpa [possible] using atom hy
  rcases hy with rfl | hy
  · simpa [possible] using atom (.inr hx)
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    constructor
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inl rfl⟩⟩
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inr rfl⟩⟩

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def legal (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

set_option maxRecDepth 2000 in
private theorem gate_table (w ws : List W) (hw : w ⊆ ws) (g : Gate) (hg : legal g) :
    ∃ z, possible ws z ∧ ∀ k, step (w.map (bit k)) g = (w ++ [z]).map (bit k) := by
  have mem (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ ws :=
    (read_wire w i).imp_right (fun h => hw h)
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at hlen
  cases args with
  | nil =>
    rcases hop with rfl | rfl
    · exact ⟨BitVec.allOnes 640, by simp [possible],
        by intro k; simp only [step, GateOp.eval, List.map_append, List.map_cons, List.map_nil, List.all_nil, bit, BitVec.getElem_allOnes]⟩
    · exact ⟨0, by simp [possible], by simp [step, GateOp.eval, bit]⟩
  | cons i tail =>
    cases tail with
    | nil =>
      rcases hop with rfl | rfl
      · exact ⟨_, atom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
      · exact ⟨_, atom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
    | cons j tail =>
      cases tail with
      | cons => simp at hlen
      | nil =>
        rcases hop with rfl | rfl
        · exact ⟨_, (pair (mem i) (mem j)).1,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩
        · exact ⟨_, (pair (mem i) (mem j)).2,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩

private def represents (available : Finset W) (w : List W) : Prop :=
  ∀ u ∈ w, u = 0 ∨ u = BitVec.allOnes 640 ∨ u ∈ available

private theorem classify {available : Finset W} {ws : List W} (hw : represents available ws)
    {z : W} (hz : possible ws z) :
    z = 0 ∨ z = BitVec.allOnes 640 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  have lift {t : W} (h : t = 0 ∨ t = BitVec.allOnes 640 ∨ t ∈ available) :
      t = 0 ∨ t = BitVec.allOnes 640 ∨ t ∈ available ∨
        ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ t ∈ basicOps a b :=
    h.imp_right (Or.imp_right Or.inl)
  simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hz
  rcases hz with ((h | h) | ⟨x, hx, h | ⟨y, hy, h | h⟩⟩)
  · exact .inl h
  · exact .inr (.inl h)
  · subst z; exact lift (hw _ hx)
  · subst z
    rcases hw _ hx with rfl | rfl | hu
    · left; simp
    · rw [BitVec.allOnes_and]; exact lift (hw _ hy)
    rcases hw _ hy with rfl | rfl | hv
    · left; simp
    · rw [BitVec.and_allOnes]; exact .inr (.inr (.inl hu))
    by_cases h : x = y
    · subst h; rw [BitVec.and_self]; exact .inr (.inr (.inl hu))
    · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by simp [basicOps, ops]⟩))
  · subst z
    rcases hw _ hx with rfl | rfl | hu
    · rw [show (0 : W) ||| y = y by ext i hi; simp]; exact lift (hw _ hy)
    · right; left; exact BitVec.allOnes_or
    rcases hw _ hy with rfl | rfl | hv
    · rw [show x ||| (0 : W) = x by ext i hi; simp]; exact .inr (.inr (.inl hu))
    · right; left; exact BitVec.or_allOnes
    by_cases h : x = y
    · subst h; rw [BitVec.or_self]; exact .inr (.inr (.inl hu))
    · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by simp [basicOps, ops]⟩))

private theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : represents av w)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k goal) :
    build basicOps goal gs.length av := by
  induction gs generalizing w av with
  | nil =>
    have hval : w.getD out 0 = goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i, hi⟩
    have hr := read_wire w out
    rw [hval] at hr
    rcases hr with hz | hm
    · exact False.elim ((by decide +kernel : goal ≠ (0 : W)) hz)
    · rcases hw _ hm with h | h | h
      · exact False.elim ((by decide +kernel : goal ≠ (0 : W)) h)
      · exact False.elim ((by decide +kernel : goal ≠ BitVec.allOnes 640) h)
      · exact h
  | cons g gs ih =>
    obtain ⟨z, hz, hstep⟩ := gate_table w w (fun _ h => h) g (hg g (by simp))
    have fn := ih (fun g' h => hg g' (by simp [h])) (w ++ [z])
    have he' : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, hstep] using he k
    have appendOK (h : z = 0 ∨ z = BitVec.allOnes 640 ∨ z ∈ av) :
        represents av (w ++ [z]) := by
      intro u hu
      rcases List.mem_append.mp hu with old | fresh
      · exact hw _ old
      · have eq : u = z := List.mem_singleton.mp fresh
        exact eq ▸ h
    rcases classify hw hz with h | h | h | ⟨a, ha, b, hb, hab, hop⟩
    · exact Or.inl (fn av (appendOK (.inl h)) he')
    · exact Or.inl (fn av (appendOK (.inr (.inl h))) he')
    · exact Or.inl (fn av (appendOK (.inr (.inr h))) he')
    · refine Or.inr ⟨a, ha, b, hb, hab, z, hop, fn (insert z av) ?_ he'⟩
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact (hw _ hu).imp_right (Or.imp_right (Finset.mem_insert_of_mem ·))
      · simp_all

private inductive BST
  | e
  | n (v : ℕ) (l r : BST)

private def bstMem (x : ℕ) : BST → Bool
  | .e => false
  | .n v l r =>
    if x == v then true
    else if x < v then bstMem x l
    else bstMem x r

private def allBST (p : ℕ → Bool) : BST → Bool
  | .e => true
  | .n v l r => p v && allBST p l && allBST p r

private theorem allBST_mem {p : ℕ → Bool} {t : BST} {x : ℕ}
    (ha : allBST p t = true) (hm : bstMem x t = true) : p x = true := by
  induction t with
  | e => simp [bstMem] at hm
  | n v l r ihl ihr =>
    simp only [allBST, Bool.and_eq_true] at ha
    simp only [bstMem] at hm
    split_ifs at hm with h1 h2
    · have : x = v := beq_iff_eq.mp h1
      exact this ▸ ha.1.1
    · exact ihl ha.1.2 hm
    · exact ihr ha.2 hm

private inductive WArr
  | l (w : W)
  | b (lo hi : WArr)

private def wGet : ℕ → ℕ → WArr → W
  | _, _, .l w => w
  | 0, _, .b lo _ => wGet 0 0 lo
  | d + 1, i, .b lo hi =>
    if i % 2 == 0 then wGet d (i / 2) lo else wGet d (i / 2) hi

private inductive IdBST
  | e
  | n (w : W) (id : ℕ) (l r : IdBST)

private def idOf (x : W) : IdBST → Option ℕ
  | .e => none
  | .n w id l r =>
    if x == w then some id
    else if x.toNat < w.toNat then idOf x l
    else idOf x r

private def wireArr : WArr :=
  (.b (.b (.b (.b (.b (.b (.b (.l 0xfc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00) (.l 0x0)) (.b (.l 0xffffffffffff0000ffff0000ffffffff0000ffff0000ffffffff0000ffff0000ffffffff00004c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b) (.l 0x0))) (.b (.b (.l 0xffffffffffffffffffffffffffffffffffffffff00000000000000000000000000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c0) (.l 0x0)) (.b (.l 0xffffffffffffffff000000000000000000000000000000000000000000000000000000000000000003000300030003000300030003000300030003000300030003000300030003000300030003000300) (.l 0x0)))) (.b (.b (.b (.l 0xffffffffffffffffffffffffffffffffffffffff000000600060006000600060006000600060006000600060006000600060006000600060006000600060) (.l 0x0)) (.b (.l 0xffff0000ffffffffffff00000000ffffffffffff00000000ffffffffffff00000000ffffffff00008c138c138c138c138c138c138c138c138c138c138c138c138c138c138c138c138c138c138c138c13) (.l 0x0))) (.b (.b (.l 0xffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff00000c030c030c030c030c030c030c030c030c030c030c030c030c030c030c030c030c030c030c030c03) (.l 0x0)) (.b (.l 0x0) (.l 0x0))))) (.b (.b (.b (.b (.l 0xffffffffffffffffffff000000200020002000200020002000200020002000200020002000200020002000200020002000200020) (.l 0x0)) (.b (.l 0xffff00000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffff000084118411841184118411841184118411841184118411841184118411841184118411841184118411) (.l 0x0))) (.b (.b (.l 0xffff0000000000000000ffff0000000000000000ffff0000000000000000ffff000004010401040104010401040104010401040104010401040104010401040104010401040104010401) (.l 0x0)) (.b (.l 0xffffffffffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff0000ffffffffffffcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1f) (.l 0x0)))) (.b (.b (.b (.l 0xffffffffffffffffffff0000000000000000000000000000000000000000000000800080008000800080008000800080008000800080008000800080008000800080008000800080) (.l 0x0)) (.b (.l 0xffffffff0000ffffffffffff00000000ffffffffffff00000000ffffffffffff00000000ffff0000c419c419c419c419c419c419c419c419c419c419c419c419c419c419c419c419c419c419c419c419) (.l 0x0))) (.b (.b (.l 0xffff0000ffff0000ffff00000000ffff0000ffff00000000ffff0000ffff00000000ffff000044094409440944094409440944094409440944094409440944094409440944094409440944094409) (.l 0x0)) (.b (.l 0x0) (.l 0x0)))))) (.b (.b (.b (.b (.b (.l 0xffff001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f) (.l 0x0)) (.b (.l 0xffff000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000000080108010801080108010801080108010801080108010801080108010801080108010801080108010) (.l 0x0))) (.b (.b (.l 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e0) (.l 0x0)) (.b (.l 0xffffffffffffffff00000000ffff0000000000000000ffff0000000000000000ffff00000000000013041304130413041304130413041304130413041304130413041304130413041304130413041304) (.l 0x0)))) (.b (.b (.b (.l 0xffff0000000000000000ffff0000000000000000ffff00000000000011041104110411041104110411041104110411041104110411041104110411041104110411041104) (.l 0x0)) (.b (.l 0xffffffff00000000ffffffff000000000000ffffffff000000000000ffffffff0000000000000000c018c018c018c018c018c018c018c018c018c018c018c018c018c018c018c018c018c018c018c018) (.l 0x0))) (.b (.b (.l 0xffff000000000000ffff0000000000000000ffff0000000000000000ffff000000000000000040084008400840084008400840084008400840084008400840084008400840084008400840084008) (.l 0x0)) (.b (.l 0x0) (.l 0x0))))) (.b (.b (.b (.b (.l 0xffffffffffffffffffff00000000000000000000000000400040004000400040004000400040004000400040004000400040004000400040004000400040) (.l 0x0)) (.b (.l 0xffff0000ffff0000ffff00000000ffff0000ffff00000000ffff0000ffff00000000ffff0000000088128812881288128812881288128812881288128812881288128812881288128812881288128812) (.l 0x0))) (.b (.b (.l 0xffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000008020802080208020802080208020802080208020802080208020802080208020802080208020802) (.l 0x0)) (.b (.l 0x0) (.l 0x0)))) (.b (.b (.b (.l 0xffffffffffffffffffff00000000000000000000ffffffffffffffffffff000000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a0) (.l 0x0)) (.b (.l 0xffffffffffff0000ffffffff0000ffff0000ffffffff0000ffff0000ffffffff0000ffff00000000c81ac81ac81ac81ac81ac81ac81ac81ac81ac81ac81ac81ac81ac81ac81ac81ac81ac81ac81ac81a) (.l 0x0))) (.b (.b (.l 0xffffffff00000000ffff0000ffff00000000ffff0000ffff00000000ffff0000ffff00000000480a480a480a480a480a480a480a480a480a480a480a480a480a480a480a480a480a480a480a480a) (.l 0x0)) (.b (.l 0x0) (.l 0x0))))))) (.b (.b (.b (.b (.b (.b (.l 0xffff00000000000000000000000000000000000000000000000000000000000000000000000000000000) (.l 0x0)) (.b (.l 0xffffffffffff0000ffff0000ffffffff0000ffff0000ffffffff0000ffff0000ffffffffffff4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f) (.l 0x0))) (.b (.b (.l 0xffffffffffffffffffffffffffffffffffffffff00000000000000000000ffff22e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e0) (.l 0x0)) (.b (.l 0xffffffffffffffff000000000000000000000000000000000000000000000000000000000000ffff23e023e023e023e023e023e023e023e023e023e023e023e023e023e023e023e023e023e023e023e0) (.l 0x0)))) (.b (.b (.b (.l 0xffffffffffffffffffffffffffffffffffffffffffff22e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e0) (.l 0x0)) (.b (.l 0xffff0000ffffffffffff00000000ffffffffffff00000000ffffffffffff00000000ffffffffffff8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f) (.l 0x0))) (.b (.b (.l 0xffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffffffff0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f) (.l 0x0)) (.b (.l 0x0) (.l 0x0))))) (.b (.b (.b (.b (.l 0xffffffffffffffffffffffff22e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e0) (.l 0x0)) (.b (.l 0xffff00000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff841f841f841f841f841f841f841f841f841f841f841f841f841f841f841f841f841f841f841f841f) (.l 0x0))) (.b (.b (.l 0xffff0000000000000000ffff0000000000000000ffff0000000000000000ffffffff041f041f041f041f041f041f041f041f041f041f041f041f041f041f041f041f041f041f041f041f) (.l 0x0)) (.b (.l 0x0) (.l 0x0)))) (.b (.b (.b (.l 0xffffffffffffffffffff0000000000000000000000000000000000000000ffff22e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e0) (.l 0x0)) (.b (.l 0xffffffff0000ffffffffffff00000000ffffffffffff00000000ffffffffffff00000000ffffffffc41fc41fc41fc41fc41fc41fc41fc41fc41fc41fc41fc41fc41fc41fc41fc41fc41fc41fc41fc41f) (.l 0x0))) (.b (.b (.l 0xffff0000ffff0000ffff00000000ffff0000ffff00000000ffff0000ffff00000000ffffffff441f441f441f441f441f441f441f441f441f441f441f441f441f441f441f441f441f441f441f441f) (.l 0x0)) (.b (.l 0x0) (.l 0x0)))))) (.b (.b (.b (.b (.b (.l 0xffff22e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e0) (.l 0x0)) (.b (.l 0xffff000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff801f801f801f801f801f801f801f801f801f801f801f801f801f801f801f801f801f801f801f801f) (.l 0x0))) (.b (.b (.l 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff22e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e0) (.l 0x0)) (.b (.l 0xffffffffffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff0000ffffffff0000cc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1b) (.l 0x0)))) (.b (.b (.b (.l 0xffff0000000000000000ffff0000000000000000ffff00000000ffff111f111f111f111f111f111f111f111f111f111f111f111f111f111f111f111f111f111f111f111f) (.l 0x0)) (.b (.l 0xffffffff00000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01f) (.l 0x0))) (.b (.b (.l 0xffff000000000000ffff0000000000000000ffff0000000000000000ffff000000000000ffff401f401f401f401f401f401f401f401f401f401f401f401f401f401f401f401f401f401f401f401f) (.l 0x0)) (.b (.l 0x0) (.l 0x0))))) (.b (.b (.b (.b (.l 0xffffffffffffffffffff00000000000000000000ffff22e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e0) (.l 0x0)) (.b (.l 0xffff0000ffff0000ffff00000000ffff0000ffff00000000ffff0000ffff00000000ffff0000ffff881f881f881f881f881f881f881f881f881f881f881f881f881f881f881f881f881f881f881f881f) (.l 0x0))) (.b (.b (.l 0xffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000ffff081f081f081f081f081f081f081f081f081f081f081f081f081f081f081f081f081f081f081f081f) (.l 0x0)) (.b (.l 0x0) (.l 0x0)))) (.b (.b (.b (.l 0xffffffffffffffffffff00000000000000000000ffffffffffffffffffffffff22e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e0) (.l 0x0)) (.b (.l 0xffffffffffff0000ffffffff0000ffff0000ffffffff0000ffff0000ffffffff0000ffff0000ffffc81fc81fc81fc81fc81fc81fc81fc81fc81fc81fc81fc81fc81fc81fc81fc81fc81fc81fc81fc81f) (.l 0x0))) (.b (.b (.l 0xffffffff00000000ffff0000ffff00000000ffff0000ffff00000000ffff0000ffff0000ffff481f481f481f481f481f481f481f481f481f481f481f481f481f481f481f481f481f481f481f481f) (.l 0x0)) (.b (.l 0x0) (.l 0x0))))))))

private def wireW (i : ℕ) : W := wGet 7 i wireArr

private def wireIdTree : IdBST :=
  (.n 0xffff000000000000ffff0000000000000000ffff0000000000000000ffff000000000000000040084008400840084008400840084008400840084008400840084008400840084008400840084008 26 (.n 0xffffffffffffffffffff0000000000000000000000000000000000000000ffff22e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e0 13 (.n 0xffffffffffffffffffff00000000000000000000000000400040004000400040004000400040004000400040004000400040004000400040004000400040 6 (.n 0xffff22e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e0 3 (.n 0xffff00000000000000000000000000000000000000000000000000000000000000000000000000000000 1 (.n 0xfc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00 0 .e .e) (.n 0xffff001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f 2 .e .e)) (.n 0xffffffffffffffffffffffff22e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e0 5 (.n 0xffffffffffffffffffff000000200020002000200020002000200020002000200020002000200020002000200020002000200020 4 .e .e) .e)) (.n 0xffff0000000000000000ffff0000000000000000ffff00000000000011041104110411041104110411041104110411041104110411041104110411041104110411041104 10 (.n 0xffffffffffffffffffffffffffffffffffffffff000000600060006000600060006000600060006000600060006000600060006000600060006000600060 8 (.n 0xffffffffffffffffffff00000000000000000000ffff22e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e0 7 .e .e) (.n 0xffffffffffffffffffffffffffffffffffffffffffff22e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e0 9 .e .e)) (.n 0xffffffffffffffffffff0000000000000000000000000000000000000000000000800080008000800080008000800080008000800080008000800080008000800080008000800080 12 (.n 0xffff0000000000000000ffff0000000000000000ffff00000000ffff111f111f111f111f111f111f111f111f111f111f111f111f111f111f111f111f111f111f111f111f 11 .e .e) .e))) (.n 0xffff0000000000000000ffff0000000000000000ffff0000000000000000ffff000004010401040104010401040104010401040104010401040104010401040104010401040104010401 20 (.n 0xffffffffffffffffffffffffffffffffffffffff00000000000000000000ffff22e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e0 17 (.n 0xffffffffffffffffffff00000000000000000000ffffffffffffffffffffffff22e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e0 15 (.n 0xffffffffffffffffffff00000000000000000000ffffffffffffffffffff000000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a0 14 .e .e) (.n 0xffffffffffffffffffffffffffffffffffffffff00000000000000000000000000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c0 16 .e .e)) (.n 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff22e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e0 19 (.n 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e0 18 .e .e) .e)) (.n 0xffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000ffff081f081f081f081f081f081f081f081f081f081f081f081f081f081f081f081f081f081f081f081f 23 (.n 0xffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000008020802080208020802080208020802080208020802080208020802080208020802080208020802 22 (.n 0xffff0000000000000000ffff0000000000000000ffff0000000000000000ffffffff041f041f041f041f041f041f041f041f041f041f041f041f041f041f041f041f041f041f041f041f 21 .e .e) .e) (.n 0xffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffffffff0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f 25 (.n 0xffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff00000c030c030c030c030c030c030c030c030c030c030c030c030c030c030c030c030c030c030c030c03 24 .e .e) .e)))) (.n 0xffff0000ffffffffffff00000000ffffffffffff00000000ffffffffffff00000000ffffffff00008c138c138c138c138c138c138c138c138c138c138c138c138c138c138c138c138c138c138c138c13 40 (.n 0xffffffffffff0000ffff0000ffffffff0000ffff0000ffffffff0000ffff0000ffffffffffff4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f 33 (.n 0xffffffff00000000ffff0000ffff00000000ffff0000ffff00000000ffff0000ffff00000000480a480a480a480a480a480a480a480a480a480a480a480a480a480a480a480a480a480a480a480a 30 (.n 0xffff0000ffff0000ffff00000000ffff0000ffff00000000ffff0000ffff00000000ffff000044094409440944094409440944094409440944094409440944094409440944094409440944094409 28 (.n 0xffff000000000000ffff0000000000000000ffff0000000000000000ffff000000000000ffff401f401f401f401f401f401f401f401f401f401f401f401f401f401f401f401f401f401f401f401f 27 .e .e) (.n 0xffff0000ffff0000ffff00000000ffff0000ffff00000000ffff0000ffff00000000ffffffff441f441f441f441f441f441f441f441f441f441f441f441f441f441f441f441f441f441f441f441f 29 .e .e)) (.n 0xffffffffffff0000ffff0000ffffffff0000ffff0000ffffffff0000ffff0000ffffffff00004c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b 32 (.n 0xffffffff00000000ffff0000ffff00000000ffff0000ffff00000000ffff0000ffff0000ffff481f481f481f481f481f481f481f481f481f481f481f481f481f481f481f481f481f481f481f481f 31 .e .e) .e)) (.n 0xffff00000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff841f841f841f841f841f841f841f841f841f841f841f841f841f841f841f841f841f841f841f841f 37 (.n 0xffff000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff801f801f801f801f801f801f801f801f801f801f801f801f801f801f801f801f801f801f801f801f 35 (.n 0xffff000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000000080108010801080108010801080108010801080108010801080108010801080108010801080108010 34 .e .e) (.n 0xffff00000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffff000084118411841184118411841184118411841184118411841184118411841184118411841184118411 36 .e .e)) (.n 0xffff0000ffff0000ffff00000000ffff0000ffff00000000ffff0000ffff00000000ffff0000ffff881f881f881f881f881f881f881f881f881f881f881f881f881f881f881f881f881f881f881f881f 39 (.n 0xffff0000ffff0000ffff00000000ffff0000ffff00000000ffff0000ffff00000000ffff0000000088128812881288128812881288128812881288128812881288128812881288128812881288128812 38 .e .e) .e))) (.n 0xffffffffffff0000ffffffff0000ffff0000ffffffff0000ffff0000ffffffff0000ffff0000ffffc81fc81fc81fc81fc81fc81fc81fc81fc81fc81fc81fc81fc81fc81fc81fc81fc81fc81fc81fc81f 47 (.n 0xffffffff0000ffffffffffff00000000ffffffffffff00000000ffffffffffff00000000ffff0000c419c419c419c419c419c419c419c419c419c419c419c419c419c419c419c419c419c419c419c419 44 (.n 0xffffffff00000000ffffffff000000000000ffffffff000000000000ffffffff0000000000000000c018c018c018c018c018c018c018c018c018c018c018c018c018c018c018c018c018c018c018c018 42 (.n 0xffff0000ffffffffffff00000000ffffffffffff00000000ffffffffffff00000000ffffffffffff8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f 41 .e .e) (.n 0xffffffff00000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01f 43 .e .e)) (.n 0xffffffffffff0000ffffffff0000ffff0000ffffffff0000ffff0000ffffffff0000ffff00000000c81ac81ac81ac81ac81ac81ac81ac81ac81ac81ac81ac81ac81ac81ac81ac81ac81ac81ac81ac81a 46 (.n 0xffffffff0000ffffffffffff00000000ffffffffffff00000000ffffffffffff00000000ffffffffc41fc41fc41fc41fc41fc41fc41fc41fc41fc41fc41fc41fc41fc41fc41fc41fc41fc41fc41fc41f 45 .e .e) .e)) (.n 0xffffffffffffffff00000000ffff0000000000000000ffff0000000000000000ffff00000000000013041304130413041304130413041304130413041304130413041304130413041304130413041304 50 (.n 0xffffffffffffffff000000000000000000000000000000000000000000000000000000000000ffff23e023e023e023e023e023e023e023e023e023e023e023e023e023e023e023e023e023e023e023e0 49 (.n 0xffffffffffffffff000000000000000000000000000000000000000000000000000000000000000003000300030003000300030003000300030003000300030003000300030003000300030003000300 48 .e .e) .e) (.n 0xffffffffffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff0000ffffffffffffcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1f 52 (.n 0xffffffffffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff0000ffffffff0000cc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1b 51 .e .e) .e)))))

private def encode : List ℕ → ℕ
  | [] => 0
  | x :: xs => (x + 1) + 128 * encode xs

private def decode : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, c =>
    if c == 0 then []
    else ((c % 128) - 1) :: decode fuel (c / 128)

private theorem decode_encode : ∀ (fuel : ℕ) (xs : List ℕ),
    xs.length ≤ fuel → (∀ x ∈ xs, x + 1 < 128) → decode fuel (encode xs) = xs := by
  intro fuel
  induction fuel with
  | zero =>
    intro xs hl _
    cases xs with
    | nil => rfl
    | cons => simp at hl
  | succ fuel ih =>
    intro xs hl hb
    cases xs with
    | nil => simp [encode, decode]
    | cons x xs =>
      have hx : x + 1 < 128 := hb x (by simp)
      have hne : (x + 1) + 128 * encode xs ≠ 0 := by omega
      have hmod : ((x + 1) + 128 * encode xs) % 128 = x + 1 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
      have hdiv : ((x + 1) + 128 * encode xs) / 128 = encode xs := by
        rw [Nat.add_mul_div_left _ _ (by decide : 0 < 128), Nat.div_eq_of_lt hx, Nat.zero_add]
      simp only [encode, decode, beq_iff_eq, hne, ite_false, hmod, Nat.add_sub_cancel, hdiv]
      congr 1
      exact ih xs (by simp at hl; omega) (fun y hy => hb y (by simp [hy]))

private def insertNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

private theorem insertNat_length (x : ℕ) (xs : List ℕ) :
    (insertNat x xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [insertNat]
    split_ifs <;> simp [ih]

private theorem mem_insertNat (x y : ℕ) (xs : List ℕ) :
    y ∈ insertNat x xs ↔ y = x ∨ y ∈ xs := by
  induction xs with
  | nil => simp [insertNat]
  | cons z zs ih =>
    simp only [insertNat]
    split_ifs with h
    · simp
    · simp only [List.mem_cons, ih]; tauto

private def sortNat : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertNat x (sortNat xs)

private theorem sortNat_length (xs : List ℕ) : (sortNat xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sortNat, insertNat_length, ih]

private theorem mem_sortNat (y : ℕ) (xs : List ℕ) : y ∈ sortNat xs ↔ y ∈ xs := by
  induction xs with
  | nil => simp [sortNat]
  | cons x xs ih => simp [sortNat, mem_insertNat, ih]

private def strictSorted : List W → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (x.toNat < y.toNat) && strictSorted (y :: rest)

private theorem strictSorted_lt {x : W} {xs : List W}
    (h : strictSorted (x :: xs) = true) : ∀ y ∈ xs, x.toNat < y.toNat := by
  induction xs generalizing x with
  | nil => intro y hy; simp at hy
  | cons z zs ih =>
    simp only [strictSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.1
    · exact Nat.lt_trans h.1 (ih h.2 y hy)

private theorem strictSorted_nodup {ws : List W} (h : strictSorted ws = true) : ws.Nodup := by
  induction ws with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have hlt := strictSorted_lt h
      simp only [strictSorted, Bool.and_eq_true] at h
      exact List.nodup_cons.mpr ⟨fun hm => Nat.lt_irrefl _ (hlt x hm), ih h.2⟩

private def inDead (tbl : BST) (w : W) (keptIds : List ℕ) : Bool :=
  match idOf w wireIdTree with
  | none => false
  | some wid =>
    wireW wid == w &&
    decide (wid + 1 < 128) &&
    let nxt := sortNat (wid :: keptIds)
    decide (nxt.length ≤ 12) &&
    bstMem (encode nxt) tbl

private def checkPair (tbl : BST) (rem : ℕ) (aId bId : ℕ) (rIds : List ℕ) : Bool :=
  let a := wireW aId
  let b := wireW bId
  let r := rIds.map wireW
  let base := cuts r
  let sa := sep a
  let sb := sep b
  let lenR := rIds.length
  (ops a b).all fun w =>
    if w == a || w == b || r.elem w then true
    else
      let v := sep w ||| base
      (!(decide (lenR ≤ rem) && v == allP) || inDead tbl w rIds) &&
      (!(decide (lenR + 1 ≤ rem) && (v ||| sa) == allP) || inDead tbl w (aId :: rIds)) &&
      (!(decide (lenR + 1 ≤ rem) && (v ||| sb) == allP) || inDead tbl w (bId :: rIds)) &&
      (!(decide (lenR + 2 ≤ rem) && (v ||| sa ||| sb) == allP) || inDead tbl w (aId :: bId :: rIds))

private def checkState (tbl : BST) (rem : ℕ) (code : ℕ) : Bool :=
  let ids := decode 12 code
  let ws := ids.map wireW
  strictSorted ws &&
  !(ws == [goal]) &&
  ids.all (fun i => decide (i + 1 < 128)) &&
  (pairs ids).all (fun (aId, bId, rIds) => checkPair tbl rem aId bId rIds)

private def dead_0 : BST :=
  .e
private def dead_1 : BST :=
  .e
private def dead_2 : BST :=
  .e
private def dead_3 : BST :=
  (.n 0x6ac4a0b (.n 0x68cc982 (.n 0x68c4a0c .e .e) .e) (.n 0x6ac898b .e .e))
private def dead_4 : BST :=
  (.n 0x325e5898b (.n 0x315a60a0b (.n 0x315074a0b (.n 0x314a80a0b (.n 0x314884a0b (.n 0x314688a0b (.n 0x314684a0c .e .e) .e) (.n 0x314a7ca0c .e .e)) (.n 0x314e74a0c (.n 0x314c7ca0b .e .e) (.n 0x314e78a0b .e .e))) (.n 0x315664a0c (.n 0x315270a0b (.n 0x31526ca0c .e .e) (.n 0x31546ca0b .e .e)) (.n 0x315864a0b (.n 0x315668a0b .e .e) (.n 0x315a5ca0c .e .e)))) (.n 0x324e7898b (.n 0x32468898b (.n 0x315e58a0b (.n 0x315e54a0c (.n 0x315c5ca0b .e .e) .e) (.n 0x316054a0b .e .e)) (.n 0x324a8098b (.n 0x32488498b .e .e) (.n 0x324c7c98b .e .e))) (.n 0x32566898b (.n 0x32527098b (.n 0x32507498b .e .e) (.n 0x32546c98b .e .e)) (.n 0x325a6098b (.n 0x32586498b .e .e) (.n 0x325c5c98b .e .e))))) (.n 0x346250583 (.n 0x34623460a (.n 0x33526c982 (.n 0x334a7c982 (.n 0x334684982 (.n 0x32605498b .e .e) .e) (.n 0x334e74982 .e .e)) (.n 0x335a5c982 (.n 0x335664982 .e .e) (.n 0x335e54982 .e .e))) (.n 0x346244606 (.n 0x34623c608 (.n 0x346238609 .e .e) (.n 0x346240607 .e .e)) (.n 0x34624c582 (.n 0x346248605 .e .e) (.n 0x34624c604 .e .e)))) (.n 0x35623c588 (.n 0x346644282 (.n 0x346634482 (.n 0x34644c583 .e .e) (.n 0x34663c382 .e .e)) (.n 0x35623458a (.n 0x34664c203 .e .e) (.n 0x356238589 .e .e))) (.n 0x35624c584 (.n 0x356244586 (.n 0x356240587 .e .e) (.n 0x356248585 .e .e)) (.n 0x35643c587 (.n 0x356434589 .e .e) (.n 0x356444585 .e .e))))))
private def dead_5_c0 : BST :=
  (.n 0x18a53e38609 (.n 0x18a34438589 (.n 0x18a3423460a (.n 0x18a33a60a0b (.n 0x18a33864a0b (.n 0x18a33668a0b (.n 0x18a33664a0c .e .e) .e) (.n 0x18a33a5ca0c .e .e)) (.n 0x18a33e58a0b (.n 0x18a33e54a0c (.n 0x18a33c5ca0b .e .e) .e) (.n 0x18a34054a0b .e .e))) (.n 0x18a34248605 (.n 0x18a34240607 (.n 0x18a3423c608 (.n 0x18a34238609 .e .e) .e) (.n 0x18a34244606 .e .e)) (.n 0x18a34250583 (.n 0x18a3424c604 (.n 0x18a3424c582 .e .e) .e) (.n 0x18a3443458a .e .e)))) (.n 0x18a44238589 (.n 0x18a3444c584 (.n 0x18a34444586 (.n 0x18a34440587 (.n 0x18a3443c588 .e .e) .e) (.n 0x18a34448585 .e .e)) (.n 0x18a43e54a0b (.n 0x18a43a5ca0b (.n 0x18a43664a0b .e .e) .e) (.n 0x18a4423458a .e .e))) (.n 0x18a4424c584 (.n 0x18a44244586 (.n 0x18a44240587 (.n 0x18a4423c588 .e .e) .e) (.n 0x18a44248585 .e .e)) (.n 0x18a5385ca0b (.n 0x18a53660a0b (.n 0x18a5365ca0c .e .e) .e) (.n 0x18a53e3460a .e .e))))) (.n 0x18a63e44586 (.n 0x18a5403c588 (.n 0x18a53e4c582 (.n 0x18a53e44606 (.n 0x18a53e40607 (.n 0x18a53e3c608 .e .e) .e) (.n 0x18a53e48605 .e .e)) (.n 0x18a5403458a (.n 0x18a53e50583 (.n 0x18a53e4c604 .e .e) .e) (.n 0x18a54038589 .e .e))) (.n 0x18a6365ca0b (.n 0x18a54048585 (.n 0x18a54044586 (.n 0x18a54040587 .e .e) .e) (.n 0x18a5404c584 .e .e)) (.n 0x18a63e3c588 (.n 0x18a63e38589 (.n 0x18a63e3458a .e .e) .e) (.n 0x18a63e40587 .e .e)))) (.n 0x18a73a44606 (.n 0x18a73854a0b (.n 0x18a73654a0c (.n 0x18a63e4c584 (.n 0x18a63e48585 .e .e) .e) (.n 0x18a73658a0b .e .e)) (.n 0x18a73a3c608 (.n 0x18a73a38609 (.n 0x18a73a3460a .e .e) .e) (.n 0x18a73a40607 .e .e))) (.n 0x18a73c3458a (.n 0x18a73a4c604 (.n 0x18a73a4c582 (.n 0x18a73a48605 .e .e) .e) (.n 0x18a73a50583 .e .e)) (.n 0x18a73c40587 (.n 0x18a73c3c588 (.n 0x18a73c38589 .e .e) .e) (.n 0x18a73c44586 .e .e))))))
private def dead_5_c1 : BST :=
  (.n 0x18ab3244606 (.n 0x18a93838589 (.n 0x18a9363460a (.n 0x18a83a3c588 (.n 0x18a83a3458a (.n 0x18a83654a0b (.n 0x18a73c4c584 .e .e) .e) (.n 0x18a83a38589 .e .e)) (.n 0x18a83a48585 (.n 0x18a83a44586 (.n 0x18a83a40587 .e .e) .e) (.n 0x18a83a4c584 .e .e))) (.n 0x18a93648605 (.n 0x18a93640607 (.n 0x18a9363c608 (.n 0x18a93638609 .e .e) .e) (.n 0x18a93644606 .e .e)) (.n 0x18a93650583 (.n 0x18a9364c604 (.n 0x18a9364c582 .e .e) .e) (.n 0x18a9383458a .e .e)))) (.n 0x18aa3644586 (.n 0x18a9384c584 (.n 0x18a93844586 (.n 0x18a93840587 (.n 0x18a9383c588 .e .e) .e) (.n 0x18a93848585 .e .e)) (.n 0x18aa363c588 (.n 0x18aa3638589 (.n 0x18aa363458a .e .e) .e) (.n 0x18aa3640587 .e .e))) (.n 0x18ab3054a0b (.n 0x18ab2e54a0c (.n 0x18aa364c584 (.n 0x18aa3648585 .e .e) .e) (.n 0x18ab2e58a0b .e .e)) (.n 0x18ab323c608 (.n 0x18ab3238609 (.n 0x18ab323460a .e .e) .e) (.n 0x18ab3240607 .e .e))))) (.n 0x18ad2e3460a (.n 0x18ab3448585 (.n 0x18ab343458a (.n 0x18ab324c604 (.n 0x18ab324c582 (.n 0x18ab3248605 .e .e) .e) (.n 0x18ab3250583 .e .e)) (.n 0x18ab3440587 (.n 0x18ab343c588 (.n 0x18ab3438589 .e .e) .e) (.n 0x18ab3444586 .e .e))) (.n 0x18ac323c588 (.n 0x18ac323458a (.n 0x18ac2e54a0b (.n 0x18ab344c584 .e .e) .e) (.n 0x18ac3238589 .e .e)) (.n 0x18ac3248585 (.n 0x18ac3244586 (.n 0x18ac3240587 .e .e) .e) (.n 0x18ac324c584 .e .e)))) (.n 0x18ad3038589 (.n 0x18ad2e48605 (.n 0x18ad2e40607 (.n 0x18ad2e3c608 (.n 0x18ad2e38609 .e .e) .e) (.n 0x18ad2e44606 .e .e)) (.n 0x18ad2e50583 (.n 0x18ad2e4c604 (.n 0x18ad2e4c582 .e .e) .e) (.n 0x18ad303458a .e .e))) (.n 0x18ad304c584 (.n 0x18ad3044586 (.n 0x18ad3040587 (.n 0x18ad303c588 .e .e) .e) (.n 0x18ad3048585 .e .e)) (.n 0x18ae2e38589 (.n 0x18ae2e3458a .e .e) (.n 0x18ae2e3c588 .e .e))))))
private def dead_5_c2 : BST :=
  (.n 0x19244234589 (.n 0x18b02a3458a (.n 0x18af2a4c582 (.n 0x18af2a38609 (.n 0x18ae2e4c584 (.n 0x18ae2e48585 (.n 0x18ae2e44586 .e .e) .e) (.n 0x18af2a3460a .e .e)) (.n 0x18af2a44606 (.n 0x18af2a40607 (.n 0x18af2a3c608 .e .e) .e) (.n 0x18af2a48605 .e .e))) (.n 0x18af2c3c588 (.n 0x18af2c3458a (.n 0x18af2a50583 (.n 0x18af2a4c604 .e .e) .e) (.n 0x18af2c38589 .e .e)) (.n 0x18af2c48585 (.n 0x18af2c44586 (.n 0x18af2c40587 .e .e) .e) (.n 0x18af2c4c584 .e .e)))) (.n 0x19233c5c98b (.n 0x18b02a48585 (.n 0x18b02a40587 (.n 0x18b02a3c588 (.n 0x18b02a38589 .e .e) .e) (.n 0x18b02a44586 .e .e)) (.n 0x1923386498b (.n 0x1923366898b (.n 0x18b02a4c584 .e .e) .e) (.n 0x19233a6098b .e .e))) (.n 0x1923443c587 (.n 0x1923424c583 (.n 0x1923405498b (.n 0x19233e5898b .e .e) .e) (.n 0x19234434589 .e .e)) (.n 0x19243a5c98b (.n 0x1924366498b (.n 0x19234444585 .e .e) .e) (.n 0x19243e5498b .e .e))))) (.n 0x19283a34589 (.n 0x19263e34589 (.n 0x19253e4c583 (.n 0x1925366098b (.n 0x19244244585 (.n 0x1924423c587 .e .e) .e) (.n 0x1925385c98b .e .e)) (.n 0x19254044585 (.n 0x1925403c587 (.n 0x19254034589 .e .e) .e) (.n 0x1926365c98b .e .e))) (.n 0x19273a4c583 (.n 0x1927365898b (.n 0x19263e44585 (.n 0x19263e3c587 .e .e) .e) (.n 0x1927385498b .e .e)) (.n 0x19273c44585 (.n 0x19273c3c587 (.n 0x19273c34589 .e .e) .e) (.n 0x1928365498b .e .e)))) (.n 0x192b2e5898b (.n 0x1929383c587 (.n 0x1929364c583 (.n 0x19283a44585 (.n 0x19283a3c587 .e .e) .e) (.n 0x19293834589 .e .e)) (.n 0x192a363c587 (.n 0x192a3634589 (.n 0x19293844585 .e .e) .e) (.n 0x192a3644585 .e .e))) (.n 0x192b3444585 (.n 0x192b3434589 (.n 0x192b324c583 (.n 0x192b305498b .e .e) .e) (.n 0x192b343c587 .e .e)) (.n 0x192c3234589 (.n 0x192c2e5498b .e .e) (.n 0x192c323c587 .e .e))))))
private def dead_5_c3 : BST :=
  (.n 0x19ab324c203 (.n 0x19a34244282 (.n 0x192f2c3c587 (.n 0x192e2e34589 (.n 0x192d303c587 (.n 0x192d3034589 (.n 0x192d2e4c583 .e .e) .e) (.n 0x192d3044585 .e .e)) (.n 0x192f2a4c583 (.n 0x192e2e44585 (.n 0x192e2e3c587 .e .e) .e) (.n 0x192f2c34589 .e .e))) (.n 0x19a33664982 (.n 0x19302a3c587 (.n 0x19302a34589 (.n 0x192f2c44585 .e .e) .e) (.n 0x19302a44585 .e .e)) (.n 0x19a34234482 (.n 0x19a33e54982 (.n 0x19a33a5c982 .e .e) .e) (.n 0x19a3423c382 .e .e)))) (.n 0x19a73a44282 (.n 0x19a53e44282 (.n 0x19a53e34482 (.n 0x19a5365c982 (.n 0x19a3424c203 .e .e) .e) (.n 0x19a53e3c382 .e .e)) (.n 0x19a73a34482 (.n 0x19a73654982 (.n 0x19a53e4c203 .e .e) .e) (.n 0x19a73a3c382 .e .e))) (.n 0x19a9364c203 (.n 0x19a9363c382 (.n 0x19a93634482 (.n 0x19a73a4c203 .e .e) .e) (.n 0x19a93644282 .e .e)) (.n 0x19ab323c382 (.n 0x19ab3234482 (.n 0x19ab2e54982 .e .e) .e) (.n 0x19ab3244282 .e .e))))) (.n 0x1a31222c282 (.n 0x1a311a2c503 (.n 0x19af2a34482 (.n 0x19ad2e44282 (.n 0x19ad2e3c382 (.n 0x19ad2e34482 .e .e) .e) (.n 0x19ad2e4c203 .e .e)) (.n 0x19af2a4c203 (.n 0x19af2a44282 (.n 0x19af2a3c382 .e .e) .e) (.n 0x1a311a2c482 .e .e))) (.n 0x1a311c30385 (.n 0x1a311a30484 (.n 0x1a311a30405 (.n 0x1a311a30386 .e .e) .e) (.n 0x1a311c2c483 .e .e)) (.n 0x1a311e30384 (.n 0x1a311e2c403 (.n 0x1a311e2c382 .e .e) .e) (.n 0x1a31202c383 .e .e)))) (.n 0x1a331e1c203 (.n 0x1a321a2c483 (.n 0x1a31242c283 (.n 0x1a312230284 (.n 0x1a31222c303 .e .e) .e) (.n 0x1a31262c203 .e .e)) (.n 0x1a331a1c282 (.n 0x1a32222c283 (.n 0x1a321e2c383 .e .e) .e) (.n 0x1a331a24203 .e .e))) (.n 0x1ab11c2c385 (.n 0x1ab11a2c405 (.n 0x1ab11a2c386 (.n 0x1a332214203 .e .e) .e) (.n 0x1ab11a2c484 .e .e)) (.n 0x1ab1222c284 (.n 0x1ab11e2c384 .e .e) (.n 0x1ab21a2c385 .e .e))))))
private def dead_5 : BST :=
  (.n 0x18ae2e40587 (.n 0x18a73c48585 dead_5_c0 dead_5_c1) (.n 0x192c3244585 dead_5_c2 dead_5_c3))
private def dead_6_c0 : BST :=
  (.n 0xc519d2e4c604 (.n 0xc519b3448585 (.n 0xc519b3248605 (.n 0xc519b3238609 (.n 0xc519b3054a0b (.n 0xc519b2e58a0b (.n 0xc519b2e54a0c .e .e) .e) (.n 0xc519b323460a .e .e)) (.n 0xc519b3240607 (.n 0xc519b323c608 .e .e) (.n 0xc519b3244606 .e .e))) (.n 0xc519b3438589 (.n 0xc519b3250583 (.n 0xc519b324c604 (.n 0xc519b324c582 .e .e) .e) (.n 0xc519b343458a .e .e)) (.n 0xc519b3440587 (.n 0xc519b343c588 .e .e) (.n 0xc519b3444586 .e .e)))) (.n 0xc519c324c584 (.n 0xc519c323c588 (.n 0xc519c323458a (.n 0xc519c2e54a0b (.n 0xc519b344c584 .e .e) .e) (.n 0xc519c3238589 .e .e)) (.n 0xc519c3244586 (.n 0xc519c3240587 .e .e) (.n 0xc519c3248585 .e .e))) (.n 0xc519d2e40607 (.n 0xc519d2e38609 (.n 0xc519d2e3460a .e .e) (.n 0xc519d2e3c608 .e .e)) (.n 0xc519d2e48605 (.n 0xc519d2e44606 .e .e) (.n 0xc519d2e4c582 .e .e))))) (.n 0xc519f2a38609 (.n 0xc519e2e3458a (.n 0xc519d3040587 (.n 0xc519d3038589 (.n 0xc519d303458a (.n 0xc519d2e50583 .e .e) .e) (.n 0xc519d303c588 .e .e)) (.n 0xc519d3048585 (.n 0xc519d3044586 .e .e) (.n 0xc519d304c584 .e .e))) (.n 0xc519e2e44586 (.n 0xc519e2e3c588 (.n 0xc519e2e38589 .e .e) (.n 0xc519e2e40587 .e .e)) (.n 0xc519e2e4c584 (.n 0xc519e2e48585 .e .e) (.n 0xc519f2a3460a .e .e)))) (.n 0xc519f2c38589 (.n 0xc519f2a4c582 (.n 0xc519f2a44606 (.n 0xc519f2a40607 (.n 0xc519f2a3c608 .e .e) .e) (.n 0xc519f2a48605 .e .e)) (.n 0xc519f2a50583 (.n 0xc519f2a4c604 .e .e) (.n 0xc519f2c3458a .e .e))) (.n 0xc519f2c48585 (.n 0xc519f2c40587 (.n 0xc519f2c3c588 .e .e) (.n 0xc519f2c44586 .e .e)) (.n 0xc51a02a3458a (.n 0xc519f2c4c584 .e .e) (.n 0xc51a02a38589 .e .e))))))
private def dead_6_c1 : BST :=
  (.n 0xc521b324c584 (.n 0xc51a1222c303 (.n 0xc51a11a30484 (.n 0xc51a11a2c482 (.n 0xc51a02a48585 (.n 0xc51a02a44586 (.n 0xc51a02a40587 .e .e) .e) (.n 0xc51a02a4c584 .e .e)) (.n 0xc51a11a30386 (.n 0xc51a11a2c503 .e .e) (.n 0xc51a11a30405 .e .e))) (.n 0xc51a11e2c403 (.n 0xc51a11c30385 (.n 0xc51a11c2c483 .e .e) (.n 0xc51a11e2c382 .e .e)) (.n 0xc51a1202c383 (.n 0xc51a11e30384 .e .e) (.n 0xc51a1222c282 .e .e)))) (.n 0xc51a2222c284 (.n 0xc51a21a2c405 (.n 0xc51a1262c203 (.n 0xc51a1242c283 (.n 0xc51a12230284 .e .e) .e) (.n 0xc51a21a2c386 .e .e)) (.n 0xc51a21c2c385 (.n 0xc51a21a2c484 .e .e) (.n 0xc51a21e2c384 .e .e))) (.n 0xc521b323c588 (.n 0xc521b323458a (.n 0xc521b2e54a0b .e .e) (.n 0xc521b3238589 .e .e)) (.n 0xc521b3244586 (.n 0xc521b3240587 .e .e) (.n 0xc521b3248585 .e .e))))) (.n 0xc52211a2c484 (.n 0xc521f2a38589 (.n 0xc521d2e44586 (.n 0xc521d2e3c588 (.n 0xc521d2e38589 (.n 0xc521d2e3458a .e .e) .e) (.n 0xc521d2e40587 .e .e)) (.n 0xc521d2e4c584 (.n 0xc521d2e48585 .e .e) (.n 0xc521f2a3458a .e .e))) (.n 0xc521f2a48585 (.n 0xc521f2a40587 (.n 0xc521f2a3c588 .e .e) (.n 0xc521f2a44586 .e .e)) (.n 0xc52211a2c386 (.n 0xc521f2a4c584 .e .e) (.n 0xc52211a2c405 .e .e)))) (.n 0xc529b2e48605 (.n 0xc529b2e38609 (.n 0xc5221222c284 (.n 0xc52211e2c384 (.n 0xc52211c2c385 .e .e) .e) (.n 0xc529b2e3460a .e .e)) (.n 0xc529b2e40607 (.n 0xc529b2e3c608 .e .e) (.n 0xc529b2e44606 .e .e))) (.n 0xc529b303458a (.n 0xc529b2e4c604 (.n 0xc529b2e4c582 .e .e) (.n 0xc529b2e50583 .e .e)) (.n 0xc529b303c588 (.n 0xc529b3038589 .e .e) (.n 0xc529b3040587 .e .e))))))
private def dead_6_c2 : BST :=
  (.n 0xc531b2e3c588 (.n 0xc529f1e2c382 (.n 0xc529c2e4c584 (.n 0xc529c2e3c588 (.n 0xc529c2e3458a (.n 0xc529b304c584 (.n 0xc529b3048585 .e .e) .e) (.n 0xc529c2e38589 .e .e)) (.n 0xc529c2e44586 (.n 0xc529c2e40587 .e .e) (.n 0xc529c2e48585 .e .e))) (.n 0xc529f1a30405 (.n 0xc529f1a2c503 (.n 0xc529f1a2c482 .e .e) (.n 0xc529f1a30386 .e .e)) (.n 0xc529f1c2c483 (.n 0xc529f1a30484 .e .e) (.n 0xc529f1c30385 .e .e)))) (.n 0xc52a01a2c386 (.n 0xc529f222c303 (.n 0xc529f202c383 (.n 0xc529f1e30384 (.n 0xc529f1e2c403 .e .e) .e) (.n 0xc529f222c282 .e .e)) (.n 0xc529f242c283 (.n 0xc529f2230284 .e .e) (.n 0xc529f262c203 .e .e))) (.n 0xc52a01e2c384 (.n 0xc52a01a2c484 (.n 0xc52a01a2c405 .e .e) (.n 0xc52a01c2c385 .e .e)) (.n 0xc531b2e3458a (.n 0xc52a0222c284 .e .e) (.n 0xc531b2e38589 .e .e))))) (.n 0xc539b2a4c582 (.n 0xc531f1e2c384 (.n 0xc531f1a2c386 (.n 0xc531b2e48585 (.n 0xc531b2e44586 (.n 0xc531b2e40587 .e .e) .e) (.n 0xc531b2e4c584 .e .e)) (.n 0xc531f1a2c484 (.n 0xc531f1a2c405 .e .e) (.n 0xc531f1c2c385 .e .e))) (.n 0xc539b2a3c608 (.n 0xc539b2a3460a (.n 0xc531f222c284 .e .e) (.n 0xc539b2a38609 .e .e)) (.n 0xc539b2a44606 (.n 0xc539b2a40607 .e .e) (.n 0xc539b2a48605 .e .e)))) (.n 0xc539b2c4c584 (.n 0xc539b2c3c588 (.n 0xc539b2c3458a (.n 0xc539b2a50583 (.n 0xc539b2a4c604 .e .e) .e) (.n 0xc539b2c38589 .e .e)) (.n 0xc539b2c44586 (.n 0xc539b2c40587 .e .e) (.n 0xc539b2c48585 .e .e))) (.n 0xc539c2a40587 (.n 0xc539c2a38589 (.n 0xc539c2a3458a .e .e) (.n 0xc539c2a3c588 .e .e)) (.n 0xc539c2a48585 (.n 0xc539c2a44586 .e .e) (.n 0xc539c2a4c584 .e .e))))))
private def dead_6_c3 : BST :=
  (.n 0xc541d222c284 (.n 0xc539e1a2c405 (.n 0xc539d1e30384 (.n 0xc539d1c2c483 (.n 0xc539d1a30405 (.n 0xc539d1a30386 (.n 0xc539d1a2c503 .e .e) .e) (.n 0xc539d1a30484 .e .e)) (.n 0xc539d1e2c382 (.n 0xc539d1c30385 .e .e) (.n 0xc539d1e2c403 .e .e))) (.n 0xc539d2230284 (.n 0xc539d222c282 (.n 0xc539d202c383 .e .e) (.n 0xc539d222c303 .e .e)) (.n 0xc539d262c203 (.n 0xc539d242c283 .e .e) (.n 0xc539e1a2c386 .e .e)))) (.n 0xc541b2a44586 (.n 0xc541b2a3458a (.n 0xc539e1e2c384 (.n 0xc539e1c2c385 (.n 0xc539e1a2c484 .e .e) .e) (.n 0xc539e222c284 .e .e)) (.n 0xc541b2a3c588 (.n 0xc541b2a38589 .e .e) (.n 0xc541b2a40587 .e .e))) (.n 0xc541d1a2c405 (.n 0xc541b2a4c584 (.n 0xc541b2a48585 .e .e) (.n 0xc541d1a2c386 .e .e)) (.n 0xc541d1c2c385 (.n 0xc541d1a2c484 .e .e) (.n 0xc541d1e2c384 .e .e))))) (.n 0xc549c1a2c386 (.n 0xc549b1e2c403 (.n 0xc549b1a30484 (.n 0xc549b1a30386 (.n 0xc549b1a2c503 (.n 0xc549b1a2c482 .e .e) .e) (.n 0xc549b1a30405 .e .e)) (.n 0xc549b1c30385 (.n 0xc549b1c2c483 .e .e) (.n 0xc549b1e2c382 .e .e))) (.n 0xc549b222c303 (.n 0xc549b202c383 (.n 0xc549b1e30384 .e .e) (.n 0xc549b222c282 .e .e)) (.n 0xc549b242c283 (.n 0xc549b2230284 .e .e) (.n 0xc549b262c203 .e .e)))) (.n 0xc551b1c2c385 (.n 0xc549c222c284 (.n 0xc549c1c2c385 (.n 0xc549c1a2c484 (.n 0xc549c1a2c405 .e .e) .e) (.n 0xc549c1e2c384 .e .e)) (.n 0xc551b1a2c405 (.n 0xc551b1a2c386 .e .e) (.n 0xc551b1a2c484 .e .e))) (.n 0xc55972a38609 (.n 0xc551b222c284 (.n 0xc551b1e2c384 .e .e) (.n 0xc55972a3460a .e .e)) (.n 0xc55972a40607 (.n 0xc55972a3c608 .e .e) (.n 0xc55972a44606 .e .e))))))
private def dead_6_c4 : BST :=
  (.n 0xc559a1a2c386 (.n 0xc55982a4c584 (.n 0xc55972c48585 (.n 0xc55972c38589 (.n 0xc55972a50583 (.n 0xc55972a4c604 (.n 0xc55972a4c582 .e .e) .e) (.n 0xc55972c3458a .e .e)) (.n 0xc55972c40587 (.n 0xc55972c3c588 .e .e) (.n 0xc55972c44586 .e .e))) (.n 0xc55982a3c588 (.n 0xc55982a3458a (.n 0xc55972c4c584 .e .e) (.n 0xc55982a38589 .e .e)) (.n 0xc55982a44586 (.n 0xc55982a40587 .e .e) (.n 0xc55982a48585 .e .e)))) (.n 0xc55991e2c403 (.n 0xc55991a30484 (.n 0xc55991a30386 (.n 0xc55991a2c503 (.n 0xc55991a2c482 .e .e) .e) (.n 0xc55991a30405 .e .e)) (.n 0xc55991c30385 (.n 0xc55991c2c483 .e .e) (.n 0xc55991e2c382 .e .e))) (.n 0xc5599222c303 (.n 0xc5599202c383 (.n 0xc55991e30384 .e .e) (.n 0xc5599222c282 .e .e)) (.n 0xc5599242c283 (.n 0xc55992230284 .e .e) (.n 0xc5599262c203 .e .e))))) (.n 0xc56191e2c384 (.n 0xc56172a40587 (.n 0xc559a222c284 (.n 0xc559a1c2c385 (.n 0xc559a1a2c484 (.n 0xc559a1a2c405 .e .e) .e) (.n 0xc559a1e2c384 .e .e)) (.n 0xc56172a38589 (.n 0xc56172a3458a .e .e) (.n 0xc56172a3c588 .e .e))) (.n 0xc56191a2c386 (.n 0xc56172a48585 (.n 0xc56172a44586 .e .e) (.n 0xc56172a4c584 .e .e)) (.n 0xc56191a2c484 (.n 0xc56191a2c405 .e .e) (.n 0xc56191c2c385 .e .e)))) (.n 0xc56971e2c382 (.n 0xc56971a30405 (.n 0xc56971a2c503 (.n 0xc56971a2c482 (.n 0xc5619222c284 .e .e) .e) (.n 0xc56971a30386 .e .e)) (.n 0xc56971c2c483 (.n 0xc56971a30484 .e .e) (.n 0xc56971c30385 .e .e))) (.n 0xc5697222c282 (.n 0xc56971e30384 (.n 0xc56971e2c403 .e .e) (.n 0xc5697202c383 .e .e)) (.n 0xc56972230284 (.n 0xc5697222c303 .e .e) (.n 0xc5697242c283 .e .e))))))
private def dead_6_c5 : BST :=
  (.n 0xc5796222c284 (.n 0xc57951a30484 (.n 0xc57171a2c484 (.n 0xc56981e2c384 (.n 0xc56981a2c484 (.n 0xc56981a2c405 (.n 0xc56981a2c386 .e .e) .e) (.n 0xc56981c2c385 .e .e)) (.n 0xc57171a2c386 (.n 0xc5698222c284 .e .e) (.n 0xc57171a2c405 .e .e))) (.n 0xc57951a2c482 (.n 0xc57171e2c384 (.n 0xc57171c2c385 .e .e) (.n 0xc5717222c284 .e .e)) (.n 0xc57951a30386 (.n 0xc57951a2c503 .e .e) (.n 0xc57951a30405 .e .e)))) (.n 0xc57952230284 (.n 0xc57951e30384 (.n 0xc57951e2c382 (.n 0xc57951c30385 (.n 0xc57951c2c483 .e .e) .e) (.n 0xc57951e2c403 .e .e)) (.n 0xc5795222c282 (.n 0xc5795202c383 .e .e) (.n 0xc5795222c303 .e .e))) (.n 0xc57961a2c405 (.n 0xc5795262c203 (.n 0xc5795242c283 .e .e) (.n 0xc57961a2c386 .e .e)) (.n 0xc57961c2c385 (.n 0xc57961a2c484 .e .e) (.n 0xc57961e2c384 .e .e))))) (.n 0xc919d2e4c583 (.n 0xc919b324c583 (.n 0xc58151e2c384 (.n 0xc58151a2c484 (.n 0xc58151a2c405 (.n 0xc58151a2c386 .e .e) .e) (.n 0xc58151c2c385 .e .e)) (.n 0xc919b2e5898b (.n 0xc5815222c284 .e .e) (.n 0xc919b305498b .e .e))) (.n 0xc919c2e5498b (.n 0xc919b343c587 (.n 0xc919b3434589 .e .e) (.n 0xc919b3444585 .e .e)) (.n 0xc919c323c587 (.n 0xc919c3234589 .e .e) (.n 0xc919c3244585 .e .e)))) (.n 0xc919f2c3c587 (.n 0xc919e2e3c587 (.n 0xc919d3044585 (.n 0xc919d303c587 (.n 0xc919d3034589 .e .e) .e) (.n 0xc919e2e34589 .e .e)) (.n 0xc919f2a4c583 (.n 0xc919e2e44585 .e .e) (.n 0xc919f2c34589 .e .e))) (.n 0xc91a02a44585 (.n 0xc91a02a34589 (.n 0xc919f2c44585 .e .e) (.n 0xc91a02a3c587 .e .e)) (.n 0xc91a11e2c383 (.n 0xc91a11a2c483 .e .e) (.n 0xc91a1222c283 .e .e))))))
private def dead_6_c6 : BST :=
  (.n 0xc939d1a2c483 (.n 0xc929c2e3c587 (.n 0xc921f2a3c587 (.n 0xc921d2e34589 (.n 0xc921b323c587 (.n 0xc921b3234589 (.n 0xc921b2e5498b .e .e) .e) (.n 0xc921b3244585 .e .e)) (.n 0xc921d2e44585 (.n 0xc921d2e3c587 .e .e) (.n 0xc921f2a34589 .e .e))) (.n 0xc929b3034589 (.n 0xc92211a2c385 (.n 0xc921f2a44585 .e .e) (.n 0xc929b2e4c583 .e .e)) (.n 0xc929b3044585 (.n 0xc929b303c587 .e .e) (.n 0xc929c2e34589 .e .e)))) (.n 0xc931f1a2c385 (.n 0xc92a01a2c385 (.n 0xc929f1e2c383 (.n 0xc929f1a2c483 (.n 0xc929c2e44585 .e .e) .e) (.n 0xc929f222c283 .e .e)) (.n 0xc931b2e3c587 (.n 0xc931b2e34589 .e .e) (.n 0xc931b2e44585 .e .e))) (.n 0xc939b2c44585 (.n 0xc939b2c34589 (.n 0xc939b2a4c583 .e .e) (.n 0xc939b2c3c587 .e .e)) (.n 0xc939c2a3c587 (.n 0xc939c2a34589 .e .e) (.n 0xc939c2a44585 .e .e))))) (.n 0xc95982a34589 (.n 0xc949b1e2c383 (.n 0xc941b2a3c587 (.n 0xc939e1a2c385 (.n 0xc939d222c283 (.n 0xc939d1e2c383 .e .e) .e) (.n 0xc941b2a34589 .e .e)) (.n 0xc941d1a2c385 (.n 0xc941b2a44585 .e .e) (.n 0xc949b1a2c483 .e .e))) (.n 0xc95972a4c583 (.n 0xc949c1a2c385 (.n 0xc949b222c283 .e .e) (.n 0xc951b1a2c385 .e .e)) (.n 0xc95972c3c587 (.n 0xc95972c34589 .e .e) (.n 0xc95972c44585 .e .e)))) (.n 0xc96172a44585 (.n 0xc9599222c283 (.n 0xc95991a2c483 (.n 0xc95982a44585 (.n 0xc95982a3c587 .e .e) .e) (.n 0xc95991e2c383 .e .e)) (.n 0xc96172a34589 (.n 0xc959a1a2c385 .e .e) (.n 0xc96172a3c587 .e .e))) (.n 0xc9697222c283 (.n 0xc96971a2c483 (.n 0xc96191a2c385 .e .e) (.n 0xc96971e2c383 .e .e)) (.n 0xc97171a2c385 (.n 0xc96981a2c385 .e .e) (.n 0xc97951a2c483 .e .e))))))
private def dead_6_c7 : BST :=
  (.n 0xcd39d1a24203 (.n 0xcd1a11a1c282 (.n 0xcd19d2e34482 (.n 0xcd19b3234482 (.n 0xc98151a2c385 (.n 0xc97961a2c385 (.n 0xc9795222c283 .e .e) .e) (.n 0xcd19b2e54982 .e .e)) (.n 0xcd19b3244282 (.n 0xcd19b323c382 .e .e) (.n 0xcd19b324c203 .e .e))) (.n 0xcd19f2a34482 (.n 0xcd19d2e44282 (.n 0xcd19d2e3c382 .e .e) (.n 0xcd19d2e4c203 .e .e)) (.n 0xcd19f2a44282 (.n 0xcd19f2a3c382 .e .e) (.n 0xcd19f2a4c203 .e .e)))) (.n 0xcd29f1a24203 (.n 0xcd29b2e3c382 (.n 0xcd1a12214203 (.n 0xcd1a11e1c203 (.n 0xcd1a11a24203 .e .e) .e) (.n 0xcd29b2e34482 .e .e)) (.n 0xcd29b2e4c203 (.n 0xcd29b2e44282 .e .e) (.n 0xcd29f1a1c282 .e .e))) (.n 0xcd39b2a3c382 (.n 0xcd29f2214203 (.n 0xcd29f1e1c203 .e .e) (.n 0xcd39b2a34482 .e .e)) (.n 0xcd39b2a4c203 (.n 0xcd39b2a44282 .e .e) (.n 0xcd39d1a1c282 .e .e))))) (.n 0xcd6971e1c203 (.n 0xcd5972a44282 (.n 0xcd49b1e1c203 (.n 0xcd49b1a1c282 (.n 0xcd39d2214203 (.n 0xcd39d1e1c203 .e .e) .e) (.n 0xcd49b1a24203 .e .e)) (.n 0xcd5972a34482 (.n 0xcd49b2214203 .e .e) (.n 0xcd5972a3c382 .e .e))) (.n 0xcd5991e1c203 (.n 0xcd5991a1c282 (.n 0xcd5972a4c203 .e .e) (.n 0xcd5991a24203 .e .e)) (.n 0xcd6971a1c282 (.n 0xcd5992214203 .e .e) (.n 0xcd6971a24203 .e .e)))) (.n 0xd188d1624203 (.n 0xcd7952214203 (.n 0xcd7951a24203 (.n 0xcd7951a1c282 (.n 0xcd6972214203 .e .e) .e) (.n 0xcd7951e1c203 .e .e)) (.n 0xd188d161c303 (.n 0xd188d161c282 .e .e) (.n 0xd188d1620283 .e .e))) (.n 0xd18911614203 (.n 0xd188e161c283 (.n 0xd188d181c284 .e .e) (.n 0xd188f161c203 .e .e)) (.n 0xd198d0e14203 (.n 0xd190d161c283 .e .e) (.n 0xd588d161c284 .e .e))))))
private def dead_6 : BST :=
  (.n 0xc55972a48605 (.n 0xc529b3044586 (.n 0xc51a02a3c588 dead_6_c0 dead_6_c1) (.n 0xc539d1a2c482 dead_6_c2 dead_6_c3)) (.n 0xc91a21a2c385 (.n 0xc5697262c203 dead_6_c4 dead_6_c5) (.n 0xc97951e2c383 dead_6_c6 dead_6_c7)))
private def dead_7_c0 : BST :=
  (.n 0x628cd991a30386 (.n 0x628cd972c40587 (.n 0x628cd972a4c582 (.n 0x628cd972a40607 (.n 0x628cd972a38609 (.n 0x628cd972a3460a .e .e) (.n 0x628cd972a3c608 .e .e)) (.n 0x628cd972a48605 (.n 0x628cd972a44606 .e .e) .e)) (.n 0x628cd972c3458a (.n 0x628cd972a50583 (.n 0x628cd972a4c604 .e .e) .e) (.n 0x628cd972c3c588 (.n 0x628cd972c38589 .e .e) .e))) (.n 0x628cd982a40587 (.n 0x628cd982a3458a (.n 0x628cd972c48585 (.n 0x628cd972c44586 .e .e) (.n 0x628cd972c4c584 .e .e)) (.n 0x628cd982a3c588 (.n 0x628cd982a38589 .e .e) .e)) (.n 0x628cd982a4c584 (.n 0x628cd982a48585 (.n 0x628cd982a44586 .e .e) .e) (.n 0x628cd991a2c503 (.n 0x628cd991a2c482 .e .e) .e)))) (.n 0x628cd99262c203 (.n 0x628cd991e30384 (.n 0x628cd991c30385 (.n 0x628cd991a30484 (.n 0x628cd991a30405 .e .e) (.n 0x628cd991c2c483 .e .e)) (.n 0x628cd991e2c403 (.n 0x628cd991e2c382 .e .e) .e)) (.n 0x628cd99222c303 (.n 0x628cd99222c282 (.n 0x628cd99202c383 .e .e) .e) (.n 0x628cd99242c283 (.n 0x628cd992230284 .e .e) .e))) (.n 0x628cd9a222c284 (.n 0x628cd9a1a2c484 (.n 0x628cd9a1a2c405 (.n 0x628cd9a1a2c386 .e .e) .e) (.n 0x628cd9a1e2c384 (.n 0x628cd9a1c2c385 .e .e) .e)) (.n 0x628ce172a3c588 (.n 0x628ce172a38589 (.n 0x628ce172a3458a .e .e) .e) (.n 0x628ce172a44586 (.n 0x628ce172a40587 .e .e) .e)))))
private def dead_7_c1 : BST :=
  (.n 0x628ce981a2c405 (.n 0x628ce971c2c483 (.n 0x628ce19222c284 (.n 0x628ce191a2c484 (.n 0x628ce191a2c386 (.n 0x628ce172a4c584 .e .e) (.n 0x628ce191a2c405 .e .e)) (.n 0x628ce191e2c384 (.n 0x628ce191c2c385 .e .e) .e)) (.n 0x628ce971a30386 (.n 0x628ce971a2c503 (.n 0x628ce971a2c482 .e .e) .e) (.n 0x628ce971a30484 (.n 0x628ce971a30405 .e .e) .e))) (.n 0x628ce97222c282 (.n 0x628ce971e2c403 (.n 0x628ce971e2c382 (.n 0x628ce971c30385 .e .e) .e) (.n 0x628ce97202c383 (.n 0x628ce971e30384 .e .e) .e)) (.n 0x628ce97242c283 (.n 0x628ce972230284 (.n 0x628ce97222c303 .e .e) .e) (.n 0x628ce981a2c386 (.n 0x628ce97262c203 .e .e) .e)))) (.n 0x628cf951a30386 (.n 0x628cf171a2c484 (.n 0x628ce98222c284 (.n 0x628ce981c2c385 (.n 0x628ce981a2c484 .e .e) (.n 0x628ce981e2c384 .e .e)) (.n 0x628cf171a2c405 (.n 0x628cf171a2c386 .e .e) .e)) (.n 0x628cf17222c284 (.n 0x628cf171e2c384 (.n 0x628cf171c2c385 .e .e) .e) (.n 0x628cf951a2c503 (.n 0x628cf951a2c482 .e .e) .e))) (.n 0x628cf951e2c403 (.n 0x628cf951c2c483 (.n 0x628cf951a30484 (.n 0x628cf951a30405 .e .e) .e) (.n 0x628cf951e2c382 (.n 0x628cf951c30385 .e .e) .e)) (.n 0x628cf95222c282 (.n 0x628cf95202c383 (.n 0x628cf951e30384 .e .e) .e) (.n 0x628cf952230284 (.n 0x628cf95222c303 .e .e) .e)))))
private def dead_7_c2 : BST :=
  (.n 0x6290d972a40587 (.n 0x628d015222c284 (.n 0x628cf96222c284 (.n 0x628cf961a2c484 (.n 0x628cf961a2c386 (.n 0x628cf95262c203 .e .e) (.n 0x628cf961a2c405 .e .e)) (.n 0x628cf961e2c384 (.n 0x628cf961c2c385 .e .e) .e)) (.n 0x628d0151a2c484 (.n 0x628d0151a2c405 (.n 0x628d0151a2c386 .e .e) .e) (.n 0x628d0151e2c384 (.n 0x628d0151c2c385 .e .e) .e))) (.n 0x628d08f161c203 (.n 0x628d08d1624203 (.n 0x628d08d161c303 (.n 0x628d08d161c282 .e .e) (.n 0x628d08d1620283 .e .e)) (.n 0x628d08e161c283 (.n 0x628d08d181c284 .e .e) .e)) (.n 0x6290d972a3458a (.n 0x628d10d161c284 (.n 0x628d0911614203 .e .e) .e) (.n 0x6290d972a3c588 (.n 0x6290d972a38589 .e .e) .e)))) (.n 0x6290e971c2c385 (.n 0x6290d991c2c385 (.n 0x6290d991a2c386 (.n 0x6290d972a48585 (.n 0x6290d972a44586 .e .e) (.n 0x6290d972a4c584 .e .e)) (.n 0x6290d991a2c484 (.n 0x6290d991a2c405 .e .e) .e)) (.n 0x6290e971a2c386 (.n 0x6290d99222c284 (.n 0x6290d991e2c384 .e .e) .e) (.n 0x6290e971a2c484 (.n 0x6290e971a2c405 .e .e) .e))) (.n 0x6290f951c2c385 (.n 0x6290f951a2c386 (.n 0x6290e97222c284 (.n 0x6290e971e2c384 .e .e) .e) (.n 0x6290f951a2c484 (.n 0x6290f951a2c405 .e .e) .e)) (.n 0x629108d161c284 (.n 0x6290f95222c284 (.n 0x6290f951e2c384 .e .e) .e) (.n 0x6294d971a2c503 (.n 0x6294d971a2c482 .e .e) .e)))))
private def dead_7_c3 : BST :=
  (.n 0x6294e17222c284 (.n 0x6294d97262c203 (.n 0x6294d971e30384 (.n 0x6294d971c30385 (.n 0x6294d971a30484 (.n 0x6294d971a30405 .e .e) (.n 0x6294d971c2c483 .e .e)) (.n 0x6294d971e2c403 (.n 0x6294d971e2c382 .e .e) .e)) (.n 0x6294d97222c303 (.n 0x6294d97222c282 (.n 0x6294d97202c383 .e .e) .e) (.n 0x6294d97242c283 (.n 0x6294d972230284 .e .e) .e))) (.n 0x6294d98222c284 (.n 0x6294d981a2c484 (.n 0x6294d981a2c405 (.n 0x6294d981a2c386 .e .e) .e) (.n 0x6294d981e2c384 (.n 0x6294d981c2c385 .e .e) .e)) (.n 0x6294e171a2c484 (.n 0x6294e171a2c405 (.n 0x6294e171a2c386 .e .e) .e) (.n 0x6294e171e2c384 (.n 0x6294e171c2c385 .e .e) .e)))) (.n 0x6298d971c2c385 (.n 0x6294f8f161c203 (.n 0x6294f8d1624203 (.n 0x6294f8d161c303 (.n 0x6294f8d161c282 .e .e) (.n 0x6294f8d1620283 .e .e)) (.n 0x6294f8e161c283 (.n 0x6294f8d181c284 .e .e) .e)) (.n 0x6298d971a2c386 (.n 0x629500d161c284 (.n 0x6294f911614203 .e .e) .e) (.n 0x6298d971a2c484 (.n 0x6298d971a2c405 .e .e) .e))) (.n 0x629cd951a30386 (.n 0x6298f8d161c284 (.n 0x6298d97222c284 (.n 0x6298d971e2c384 .e .e) .e) (.n 0x629cd951a2c503 (.n 0x629cd951a2c482 .e .e) .e)) (.n 0x629cd951c2c483 (.n 0x629cd951a30484 (.n 0x629cd951a30405 .e .e) .e) (.n 0x629cd951e2c382 (.n 0x629cd951c30385 .e .e) .e)))))
private def dead_7_c4 : BST :=
  (.n 0x629ce8f161c203 (.n 0x629cd96222c284 (.n 0x629cd95262c203 (.n 0x629cd95222c303 (.n 0x629cd95202c383 (.n 0x629cd951e30384 .e .e) (.n 0x629cd95222c282 .e .e)) (.n 0x629cd95242c283 (.n 0x629cd952230284 .e .e) .e)) (.n 0x629cd961a2c484 (.n 0x629cd961a2c405 (.n 0x629cd961a2c386 .e .e) .e) (.n 0x629cd961e2c384 (.n 0x629cd961c2c385 .e .e) .e))) (.n 0x629ce8d161c282 (.n 0x629ce151c2c385 (.n 0x629ce151a2c405 (.n 0x629ce151a2c386 .e .e) (.n 0x629ce151a2c484 .e .e)) (.n 0x629ce15222c284 (.n 0x629ce151e2c384 .e .e) .e)) (.n 0x629ce8d1624203 (.n 0x629ce8d1620283 (.n 0x629ce8d161c303 .e .e) .e) (.n 0x629ce8e161c283 (.n 0x629ce8d181c284 .e .e) .e)))) (.n 0x62a4d8d1624203 (.n 0x62a0d951e2c384 (.n 0x62a0d951a2c405 (.n 0x629cf0d161c284 (.n 0x629ce911614203 .e .e) (.n 0x62a0d951a2c386 .e .e)) (.n 0x62a0d951c2c385 (.n 0x62a0d951a2c484 .e .e) .e)) (.n 0x62a4d8d161c282 (.n 0x62a0e8d161c284 (.n 0x62a0d95222c284 .e .e) .e) (.n 0x62a4d8d1620283 (.n 0x62a4d8d161c303 .e .e) .e))) (.n 0x62a8d8d161c284 (.n 0x62a4d8f161c203 (.n 0x62a4d8e161c283 (.n 0x62a4d8d181c284 .e .e) .e) (.n 0x62a4e0d161c284 (.n 0x62a4d911614203 .e .e) .e)) (.n 0x62acb951a30386 (.n 0x62acb951a2c503 (.n 0x62acb951a2c482 .e .e) .e) (.n 0x62acb951a30484 (.n 0x62acb951a30405 .e .e) .e)))))
private def dead_7_c5 : BST :=
  (.n 0x62acc8d1620283 (.n 0x62acb961a2c484 (.n 0x62acb95222c303 (.n 0x62acb951e30384 (.n 0x62acb951e2c382 (.n 0x62acb951c30385 .e .e) (.n 0x62acb951e2c403 .e .e)) (.n 0x62acb95222c282 (.n 0x62acb95202c383 .e .e) .e)) (.n 0x62acb95262c203 (.n 0x62acb95242c283 (.n 0x62acb952230284 .e .e) .e) (.n 0x62acb961a2c405 (.n 0x62acb961a2c386 .e .e) .e))) (.n 0x62acc151a2c484 (.n 0x62acb96222c284 (.n 0x62acb961e2c384 (.n 0x62acb961c2c385 .e .e) .e) (.n 0x62acc151a2c405 (.n 0x62acc151a2c386 .e .e) .e)) (.n 0x62acc15222c284 (.n 0x62acc151e2c384 (.n 0x62acc151c2c385 .e .e) .e) (.n 0x62acc8d161c303 (.n 0x62acc8d161c282 .e .e) .e)))) (.n 0x62b0c8d161c284 (.n 0x62b0b951a2c386 (.n 0x62acc8f161c203 (.n 0x62acc8d181c284 (.n 0x62acc8d1624203 .e .e) (.n 0x62acc8e161c283 .e .e)) (.n 0x62acd0d161c284 (.n 0x62acc911614203 .e .e) .e)) (.n 0x62b0b951c2c385 (.n 0x62b0b951a2c484 (.n 0x62b0b951a2c405 .e .e) .e) (.n 0x62b0b95222c284 (.n 0x62b0b951e2c384 .e .e) .e))) (.n 0x62b4b8e161c283 (.n 0x62b4b8d1620283 (.n 0x62b4b8d161c303 (.n 0x62b4b8d161c282 .e .e) .e) (.n 0x62b4b8d181c284 (.n 0x62b4b8d1624203 .e .e) .e)) (.n 0x62b4c0d161c284 (.n 0x62b4b911614203 (.n 0x62b4b8f161c203 .e .e) .e) (.n 0x62bca8d161c282 (.n 0x62b8b8d161c284 .e .e) .e)))))
private def dead_7_c6 : BST :=
  (.n 0x648ce97222c283 (.n 0x648cd982a34589 (.n 0x62bcb0d161c284 (.n 0x62bca8e161c283 (.n 0x62bca8d1624203 (.n 0x62bca8d1620283 .e .e) (.n 0x62bca8d181c284 .e .e)) (.n 0x62bca911614203 (.n 0x62bca8f161c203 .e .e) .e)) (.n 0x648cd972c34589 (.n 0x648cd972a4c583 (.n 0x62c0a8d161c284 .e .e) .e) (.n 0x648cd972c44585 (.n 0x648cd972c3c587 .e .e) .e))) (.n 0x648ce172a34589 (.n 0x648cd991e2c383 (.n 0x648cd982a44585 (.n 0x648cd982a3c587 .e .e) (.n 0x648cd991a2c483 .e .e)) (.n 0x648cd9a1a2c385 (.n 0x648cd99222c283 .e .e) .e)) (.n 0x648ce191a2c385 (.n 0x648ce172a44585 (.n 0x648ce172a3c587 .e .e) .e) (.n 0x648ce971e2c383 (.n 0x648ce971a2c483 .e .e) .e)))) (.n 0x6490e971a2c385 (.n 0x648d0151a2c385 (.n 0x648cf951e2c383 (.n 0x648cf171a2c385 (.n 0x648ce981a2c385 .e .e) (.n 0x648cf951a2c483 .e .e)) (.n 0x648cf961a2c385 (.n 0x648cf95222c283 .e .e) .e)) (.n 0x6490d972a3c587 (.n 0x6490d972a34589 (.n 0x648d08d161c283 .e .e) .e) (.n 0x6490d991a2c385 (.n 0x6490d972a44585 .e .e) .e))) (.n 0x6494e171a2c385 (.n 0x6494d971e2c383 (.n 0x6494d971a2c483 (.n 0x6490f951a2c385 .e .e) .e) (.n 0x6494d981a2c385 (.n 0x6494d97222c283 .e .e) .e)) (.n 0x649cd951a2c483 (.n 0x6498d971a2c385 (.n 0x6494f8d161c283 .e .e) .e) (.n 0x649cd95222c283 (.n 0x649cd951e2c383 .e .e) .e)))))
private def dead_7_c7 : BST :=
  (.n 0x668ce972214203 (.n 0x64bca8d161c283 (.n 0x64acb95222c283 (.n 0x64a4d8d161c283 (.n 0x649ce8d161c283 (.n 0x649ce151a2c385 .e .e) (.n 0x64a0d951a2c385 .e .e)) (.n 0x64acb951e2c383 (.n 0x64acb951a2c483 .e .e) .e)) (.n 0x64acc8d161c283 (.n 0x64acc151a2c385 (.n 0x64acb961a2c385 .e .e) .e) (.n 0x64b4b8d161c283 (.n 0x64b0b951a2c385 .e .e) .e))) (.n 0x668cd991a24203 (.n 0x668cd972a44282 (.n 0x668cd972a3c382 (.n 0x668cd972a34482 .e .e) .e) (.n 0x668cd991a1c282 (.n 0x668cd972a4c203 .e .e) .e)) (.n 0x668ce971a1c282 (.n 0x668cd992214203 (.n 0x668cd991e1c203 .e .e) .e) (.n 0x668ce971e1c203 (.n 0x668ce971a24203 .e .e) .e)))) (.n 0x669cd951e1c203 (.n 0x6694d971a24203 (.n 0x668cf952214203 (.n 0x668cf951a24203 (.n 0x668cf951a1c282 .e .e) (.n 0x668cf951e1c203 .e .e)) (.n 0x6694d971a1c282 (.n 0x668d08d0e14203 .e .e) .e)) (.n 0x6694f8d0e14203 (.n 0x6694d972214203 (.n 0x6694d971e1c203 .e .e) .e) (.n 0x669cd951a24203 (.n 0x669cd951a1c282 .e .e) .e))) (.n 0x66acb951e1c203 (.n 0x66a4d8d0e14203 (.n 0x669ce8d0e14203 (.n 0x669cd952214203 .e .e) .e) (.n 0x66acb951a24203 (.n 0x66acb951a1c282 .e .e) .e)) (.n 0x66b4b8d0e14203 (.n 0x66acc8d0e14203 (.n 0x66acb952214203 .e .e) .e) (.n 0x68c468b0e14203 (.n 0x66bca8d0e14203 .e .e) .e)))))
private def dead_7 : BST :=
  (.n 0x629cd951e2c403 (.n 0x628cf95242c283 (.n 0x628ce172a48585 dead_7_c0 dead_7_c1) (.n 0x6294d971a30386 dead_7_c2 dead_7_c3)) (.n 0x62bca8d161c303 (.n 0x62acb951c2c483 dead_7_c4 dead_7_c5) (.n 0x649cd961a2c385 dead_7_c6 dead_7_c7)))
private def dead_8_c0 : BST :=
  (.n 0x31466cc8f161c203 (.n 0x31466cb961a2c405 (.n 0x31466cb951e2c403 (.n 0x31466cb951a30484 (.n 0x31466cb951a30386 (.n 0x31466cb951a2c503 (.n 0x31466cb951a2c482 .e .e) .e) (.n 0x31466cb951a30405 .e .e)) (.n 0x31466cb951c30385 (.n 0x31466cb951c2c483 .e .e) (.n 0x31466cb951e2c382 .e .e))) (.n 0x31466cb952230284 (.n 0x31466cb95222c282 (.n 0x31466cb95202c383 (.n 0x31466cb951e30384 .e .e) .e) (.n 0x31466cb95222c303 .e .e)) (.n 0x31466cb95262c203 (.n 0x31466cb95242c283 .e .e) (.n 0x31466cb961a2c386 .e .e)))) (.n 0x31466cc151e2c384 (.n 0x31466cc151a2c386 (.n 0x31466cb961e2c384 (.n 0x31466cb961c2c385 (.n 0x31466cb961a2c484 .e .e) .e) (.n 0x31466cb96222c284 .e .e)) (.n 0x31466cc151a2c484 (.n 0x31466cc151a2c405 .e .e) (.n 0x31466cc151c2c385 .e .e))) (.n 0x31466cc8d1620283 (.n 0x31466cc8d161c282 (.n 0x31466cc15222c284 .e .e) (.n 0x31466cc8d161c303 .e .e)) (.n 0x31466cc8d181c284 (.n 0x31466cc8d1624203 .e .e) (.n 0x31466cc8e161c283 .e .e))))) (.n 0x314674b911614203 (.n 0x314670c8d161c284 (.n 0x314670b951a2c484 (.n 0x314670b951a2c386 (.n 0x31466cd0d161c284 (.n 0x31466cc911614203 .e .e) .e) (.n 0x314670b951a2c405 .e .e)) (.n 0x314670b951e2c384 (.n 0x314670b951c2c385 .e .e) (.n 0x314670b95222c284 .e .e))) (.n 0x314674b8d1624203 (.n 0x314674b8d161c303 (.n 0x314674b8d161c282 .e .e) (.n 0x314674b8d1620283 .e .e)) (.n 0x314674b8e161c283 (.n 0x314674b8d181c284 .e .e) (.n 0x314674b8f161c203 .e .e)))) (.n 0x31467ca8f161c203 (.n 0x31467ca8d1620283 (.n 0x31467ca8d161c282 (.n 0x314678b8d161c284 (.n 0x314674c0d161c284 .e .e) .e) (.n 0x31467ca8d161c303 .e .e)) (.n 0x31467ca8d181c284 (.n 0x31467ca8d1624203 .e .e) (.n 0x31467ca8e161c283 .e .e))) (.n 0x31468468b0e14203 (.n 0x31467cb0d161c284 (.n 0x31467ca911614203 .e .e) (.n 0x314680a8d161c284 .e .e)) (.n 0x31486cb951a2c405 (.n 0x31486cb951a2c386 .e .e) (.n 0x31486cb951a2c484 .e .e))))))
private def dead_8_c1 : BST :=
  (.n 0x31565ca8d1624203 (.n 0x314c6cb8d161c284 (.n 0x314a6cb8d1624203 (.n 0x31487ca8d161c284 (.n 0x31486cc8d161c284 (.n 0x31486cb95222c284 (.n 0x31486cb951e2c384 .e .e) .e) (.n 0x314874b8d161c284 .e .e)) (.n 0x314a6cb8d161c303 (.n 0x314a6cb8d161c282 .e .e) (.n 0x314a6cb8d1620283 .e .e))) (.n 0x314a6cb911614203 (.n 0x314a6cb8e161c283 (.n 0x314a6cb8d181c284 .e .e) (.n 0x314a6cb8f161c203 .e .e)) (.n 0x314a70b8d161c284 (.n 0x314a6cc0d161c284 .e .e) (.n 0x314a7c68b0e14203 .e .e)))) (.n 0x314e6cb0d161c284 (.n 0x314e6ca8d181c284 (.n 0x314e6ca8d1620283 (.n 0x314e6ca8d161c303 (.n 0x314e6ca8d161c282 .e .e) .e) (.n 0x314e6ca8d1624203 .e .e)) (.n 0x314e6ca8f161c203 (.n 0x314e6ca8e161c283 .e .e) (.n 0x314e6ca911614203 .e .e))) (.n 0x31526c68b0e14203 (.n 0x314e7468b0e14203 (.n 0x314e70a8d161c284 .e .e) (.n 0x31506ca8d161c284 .e .e)) (.n 0x31565ca8d161c303 (.n 0x31565ca8d161c282 .e .e) (.n 0x31565ca8d1620283 .e .e))))) (.n 0x324670b951a2c385 (.n 0x315a5c68b0e14203 (.n 0x31565cb0d161c284 (.n 0x31565ca8f161c203 (.n 0x31565ca8e161c283 (.n 0x31565ca8d181c284 .e .e) .e) (.n 0x31565ca911614203 .e .e)) (.n 0x31566468b0e14203 (.n 0x315660a8d161c284 .e .e) (.n 0x31585ca8d161c284 .e .e))) (.n 0x32466cb95222c283 (.n 0x32466cb951a2c483 (.n 0x315e5468b0e14203 .e .e) (.n 0x32466cb951e2c383 .e .e)) (.n 0x32466cc151a2c385 (.n 0x32466cb961a2c385 .e .e) (.n 0x32466cc8d161c283 .e .e)))) (.n 0x33466cb951e1c203 (.n 0x324e6ca8d161c283 (.n 0x32486cb951a2c385 (.n 0x32467ca8d161c283 (.n 0x324674b8d161c283 .e .e) .e) (.n 0x324a6cb8d161c283 .e .e)) (.n 0x33466cb951a1c282 (.n 0x32565ca8d161c283 .e .e) (.n 0x33466cb951a24203 .e .e))) (.n 0x33467ca8d0e14203 (.n 0x33466cc8d0e14203 (.n 0x33466cb952214203 .e .e) (.n 0x334674b8d0e14203 .e .e)) (.n 0x334e6ca8d0e14203 (.n 0x334a6cb8d0e14203 .e .e) (.n 0x33565ca8d0e14203 .e .e))))))
private def dead_8 : BST :=
  (.n 0x31486cb951c2c385 dead_8_c0 dead_8_c1)
private def dead_9 : BST :=
  (.n 0x18a3366468b0e14203 (.n 0x18a3365ca8e161c283 (.n 0x18a3365ca8d1620283 (.n 0x18a3365ca8d161c303 (.n 0x18a3365ca8d161c282 .e .e) .e) (.n 0x18a3365ca8d181c284 (.n 0x18a3365ca8d1624203 .e .e) .e)) (.n 0x18a3365cb0d161c284 (.n 0x18a3365ca911614203 (.n 0x18a3365ca8f161c203 .e .e) .e) (.n 0x18a33660a8d161c284 .e .e))) (.n 0x18a5365c68b0e14203 (.n 0x18a33e5468b0e14203 (.n 0x18a33a5c68b0e14203 (.n 0x18a3385ca8d161c284 .e .e) .e) (.n 0x18a4365ca8d161c284 .e .e)) (.n 0x1923365ca8d161c283 (.n 0x18ab2e5468b0e14203 (.n 0x18a7365468b0e14203 .e .e) .e) (.n 0x19a3365ca8d0e14203 .e .e))))
private def dead_10 : BST :=
  (.n 0xc519b2e5468b0e14203 .e .e)

private def dead : ℕ → BST
  | 0 => dead_0
  | 1 => dead_1
  | 2 => dead_2
  | 3 => dead_3
  | 4 => dead_4
  | 5 => dead_5
  | 6 => dead_6
  | 7 => dead_7
  | 8 => dead_8
  | 9 => dead_9
  | 10 => dead_10
  | _ => .e

private theorem hvalid_0 : allBST (checkState dead_0 0) dead_1 = true := rfl
private theorem hvalid_1 : allBST (checkState dead_1 1) dead_2 = true := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_2 : allBST (checkState dead_2 2) dead_3 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_3 : allBST (checkState dead_3 3) dead_4 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_4_c0 : allBST (checkState dead_4 4) dead_5_c0 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_4_c1 : allBST (checkState dead_4 4) dead_5_c1 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_4_c2 : allBST (checkState dead_4 4) dead_5_c2 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_4_c3 : allBST (checkState dead_4 4) dead_5_c3 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_4 : allBST (checkState dead_4 4) dead_5 = true := by
  simp only [dead_5, allBST, hvalid_4_c0, hvalid_4_c1, hvalid_4_c2, hvalid_4_c3, Bool.and_true]
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c0 : allBST (checkState dead_5 5) dead_6_c0 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c1 : allBST (checkState dead_5 5) dead_6_c1 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c2 : allBST (checkState dead_5 5) dead_6_c2 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c3 : allBST (checkState dead_5 5) dead_6_c3 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c4 : allBST (checkState dead_5 5) dead_6_c4 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c5 : allBST (checkState dead_5 5) dead_6_c5 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c6 : allBST (checkState dead_5 5) dead_6_c6 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c7 : allBST (checkState dead_5 5) dead_6_c7 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5 : allBST (checkState dead_5 5) dead_6 = true := by
  simp only [dead_6, allBST, hvalid_5_c0, hvalid_5_c1, hvalid_5_c2, hvalid_5_c3, hvalid_5_c4, hvalid_5_c5, hvalid_5_c6, hvalid_5_c7, Bool.and_true]
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c0 : allBST (checkState dead_6 6) dead_7_c0 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c1 : allBST (checkState dead_6 6) dead_7_c1 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c2 : allBST (checkState dead_6 6) dead_7_c2 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c3 : allBST (checkState dead_6 6) dead_7_c3 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c4 : allBST (checkState dead_6 6) dead_7_c4 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c5 : allBST (checkState dead_6 6) dead_7_c5 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c6 : allBST (checkState dead_6 6) dead_7_c6 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c7 : allBST (checkState dead_6 6) dead_7_c7 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6 : allBST (checkState dead_6 6) dead_7 = true := by
  simp only [dead_7, allBST, hvalid_6_c0, hvalid_6_c1, hvalid_6_c2, hvalid_6_c3, hvalid_6_c4, hvalid_6_c5, hvalid_6_c6, hvalid_6_c7, Bool.and_true]
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_7_c0 : allBST (checkState dead_7 7) dead_8_c0 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_7_c1 : allBST (checkState dead_7 7) dead_8_c1 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_7 : allBST (checkState dead_7 7) dead_8 = true := by
  simp only [dead_8, allBST, hvalid_7_c0, hvalid_7_c1, Bool.and_true]
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_8 : allBST (checkState dead_8 8) dead_9 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_9 : allBST (checkState dead_9 9) dead_10 = true := by
  decide +kernel

private theorem hvalid_all (r : ℕ) (hr : r < 10) :
    allBST (checkState (dead r) r) (dead (r + 1)) = true := by
  match r with
  | 0 => exact hvalid_0
  | 1 => exact hvalid_1
  | 2 => exact hvalid_2
  | 3 => exact hvalid_3
  | 4 => exact hvalid_4
  | 5 => exact hvalid_5
  | 6 => exact hvalid_6
  | 7 => exact hvalid_7
  | 8 => exact hvalid_8
  | 9 => exact hvalid_9
  | n + 10 => omega

private def DeadCode (r : ℕ) (S : Finset W) : Prop :=
  ∃ code : ℕ, bstMem code (dead r) = true ∧ ((decode 12 code).map wireW).toFinset = S

private theorem inDead_sound {r : ℕ} {w : W} {keptIds : List ℕ}
    (hb : ∀ i ∈ keptIds, i + 1 < 128)
    (h : inDead (dead r) w keptIds = true) :
    DeadCode r (insert w (keptIds.map wireW).toFinset) := by
  unfold inDead at h
  cases hid : idOf w wireIdTree with
  | none => simp [hid] at h
  | some wid =>
    simp only [hid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨hw, hwid⟩, hlen, hmem⟩
    refine ⟨encode (sortNat (wid :: keptIds)), hmem, ?_⟩
    have hball : ∀ i ∈ sortNat (wid :: keptIds), i + 1 < 128 := by
      intro i hi
      rw [mem_sortNat] at hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact hwid
      · exact hb i hi
    rw [decode_encode 12 _ hlen hball]
    ext u
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_insert]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [mem_sortNat] at hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact Or.inl hw
      · exact Or.inr ⟨i, hi, rfl⟩
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨wid, (mem_sortNat _ _).mpr (by simp), hw⟩
      · exact ⟨i, (mem_sortNat _ _).mpr (List.mem_cons_of_mem _ hi), rfl⟩

private theorem checkPair_sound {r aId bId : ℕ} {rIds keptIds : List ℕ} {z : W}
    (hcp : checkPair (dead r) r aId bId rIds = true)
    (hb : ∀ i ∈ aId :: bId :: rIds, i + 1 < 128)
    (hz : z ∈ basicOps (wireW aId) (wireW bId))
    (hnot : z ≠ wireW aId ∧ z ≠ wireW bId ∧ z ∉ rIds.map wireW)
    (hk : keptIds ∈ keepChoices aId bId rIds)
    (hlen : keptIds.length ≤ r)
    (hcut : cuts (z :: keptIds.map wireW) = allP) :
    DeadCode r (insert z (keptIds.map wireW).toFinset) := by
  unfold checkPair at hcp
  have hze := List.all_eq_true.mp hcp z (List.mem_toFinset.mp hz)
  have hcond : (z == wireW aId || z == wireW bId || (rIds.map wireW).elem z) = false := by
    simp [hnot.1, hnot.2.1, hnot.2.2]
  simp only [hcond, Bool.false_eq_true, ite_false, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at hze
  have hbk : ∀ i ∈ keptIds, i + 1 < 128 := by
    simp only [keepChoices, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact fun i hi => hb i (by simp [hi])
    · exact fun i hi => hb i (by rcases List.mem_cons.mp hi with rfl | hi <;> simp [hi])
    · exact fun i hi => hb i (by rcases List.mem_cons.mp hi with rfl | hi <;> simp [hi])
    · exact hb
  simp only [keepChoices, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · simp only [cuts, List.foldr_cons] at hcut
    apply inDead_sound hbk
    rcases hze.1.1.1 with (h1 | h2) | h3
    · exact False.elim (h1 hlen)
    · exact False.elim (h2 hcut)
    · exact h3
  · simp only [List.map_cons, cuts, List.foldr_cons] at hcut
    simp only [List.length_cons] at hlen
    have hcut' : (sep z ||| cuts (rIds.map wireW)) ||| sep (wireW aId) = allP := by
      rw [← hcut]; unfold cuts; ac_rfl
    apply inDead_sound hbk
    rcases hze.1.1.2 with (h1 | h2) | h3
    · exact False.elim (h1 hlen)
    · exact False.elim (h2 hcut')
    · exact h3
  · simp only [List.map_cons, cuts, List.foldr_cons] at hcut
    simp only [List.length_cons] at hlen
    have hcut' : (sep z ||| cuts (rIds.map wireW)) ||| sep (wireW bId) = allP := by
      rw [← hcut]; unfold cuts; ac_rfl
    apply inDead_sound hbk
    rcases hze.1.2 with (h1 | h2) | h3
    · exact False.elim (h1 hlen)
    · exact False.elim (h2 hcut')
    · exact h3
  · simp only [List.map_cons, cuts, List.foldr_cons] at hcut
    simp only [List.length_cons] at hlen
    have hcut' : ((sep z ||| cuts (rIds.map wireW)) ||| sep (wireW aId)) ||| sep (wireW bId) = allP := by
      rw [← hcut]; unfold cuts; ac_rfl
    apply inDead_sound hbk
    rcases hze.2 with (h1 | h2) | h3
    · exact False.elim (h1 hlen)
    · exact False.elim (h2 hcut')
    · exact h3

private theorem dead_sound : ∀ r ≤ 10, ∀ S : Finset W, DeadCode r S → ¬ live basicOps goal r S := by
  intro r
  induction r with
  | zero =>
    intro _ S ⟨code, hmem, _⟩ _
    simp [dead, dead_0, bstMem] at hmem
  | succ r ih =>
    intro hr S ⟨code, hmem, hS⟩ hl
    have hchk := allBST_mem (hvalid_all r (by omega)) hmem
    unfold checkState at hchk
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hchk
    rcases hchk with ⟨⟨⟨hsort, hnegoal⟩, hallB⟩, hpairs⟩
    set ids := decode 12 code
    have hndW : (ids.map wireW).Nodup := strictSorted_nodup hsort
    have hallB' : ∀ i ∈ ids, i + 1 < 128 := fun i hi =>
      decide_eq_true_eq.mp (List.all_eq_true.mp hallB i hi)
    rcases first_live hl with hdone | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · exact hnegoal (singleton_list hndW (hS.trans hdone))
    · have ha' : a ∈ ids.map wireW := List.mem_toFinset.mp (hS ▸ ha)
      have hb' : b ∈ ids.map wireW := List.mem_toFinset.mp (hS ▸ hb)
      obtain ⟨aId, haId, rfl⟩ := List.mem_map.mp ha'
      obtain ⟨bId, hbId, rfl⟩ := List.mem_map.mp hb'
      have habId : aId ≠ bId := fun e => hab (e ▸ rfl)
      obtain ⟨rIds, hm, hp⟩ := pick_two haId hbId habId
      have go {xId yId : ℕ} (perm : ids.Perm (xId :: yId :: rIds))
          (hset : (ids.map wireW).toFinset = insert (wireW xId) (insert (wireW yId) needed))
          (hop : z ∈ basicOps (wireW xId) (wireW yId))
          (hpair : (xId, yId, rIds) ∈ pairs ids) : False := by
        obtain ⟨keptIds, hk, hnk, hfin⟩ := recover_kept_map perm hndW hset
        have hznew : z ∉ keptIds.map wireW := by
          intro hu
          apply hout
          rw [← hS, hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hndZ : (z :: keptIds.map wireW).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl' : live basicOps goal r (z :: keptIds.map wireW).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl'
        rw [List.toFinset_card_of_nodup hndZ, List.length_cons, List.length_map] at hc
        have hnot : z ≠ wireW xId ∧ z ≠ wireW yId ∧ z ∉ rIds.map wireW := by
          have hzout : z ∉ ids.map wireW := fun hu => hout (hS ▸ List.mem_toFinset.mpr hu)
          have hpW := (perm.map wireW).mem_iff (a := z)
          simp only [List.map_cons, List.mem_cons] at hpW
          exact ⟨fun e => hzout (hpW.mpr (.inl e)),
                 fun e => hzout (hpW.mpr (.inr (.inl e))),
                 fun hu => hzout (hpW.mpr (.inr (.inr hu)))⟩
        have hbx : ∀ i ∈ xId :: yId :: rIds, i + 1 < 128 := fun i hi =>
          hallB' i (perm.mem_iff.mpr hi)
        have hcp := List.all_eq_true.mp hpairs (xId, yId, rIds) hpair
        have hdc := checkPair_sound hcp hbx hop hnot hk (by omega) (cuts_full hl')
        exact ih (by omega) _ hdc (hfin ▸ tail)
      rcases hm with direct | swap
      · exact go hp (hS.trans hs) hz direct
      · exact go (hp.trans (.swap _ _ _)) (by rw [hS, hs, Finset.insert_comm])
          (ops_swap (wireW aId) (wireW bId) ▸ hz) swap

private def A : Fin 6 → Fin 6 → Bool :=
  fun (u : Fin 6) (v : Fin 6) => (870284744 : ℕ).testBit (6 * u.val + v.val)

private def posL : List (Fin 6 × Fin 6) := [(0, 3), (1, 0), (1, 1), (1, 2), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 4), (2, 5), (3, 0), (3, 1), (3, 2), (3, 4), (3, 5), (4, 0), (4, 1), (4, 4), (4, 5)]

private def negL : List (Fin 6 × Fin 6) := [(0, 0), (0, 1), (0, 2), (0, 4), (0, 5), (1, 3), (2, 3), (3, 3), (4, 2), (4, 3), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5)]

private def samp (i : Fin 640) : Fin 6 × Fin 6 :=
  if i.val < 320 then negL.getD (i.val % 16) (0, 0)
  else posL.getD ((i.val - 320) / 16) (0, 0)

private def rawInputs : List W := [0xffff001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f, 0xffffffffffffffffffff000000200020002000200020002000200020002000200020002000200020002000200020002000200020, 0xffffffffffffffffffff00000000000000000000000000400040004000400040004000400040004000400040004000400040004000400040004000400040, 0xffffffffffffffffffff0000000000000000000000000000000000000000000000800080008000800080008000800080008000800080008000800080008000800080008000800080, 0xffffffffffffffff000000000000000000000000000000000000000000000000000000000000000003000300030003000300030003000300030003000300030003000300030003000300030003000300, 0xfc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00, 0xffff0000000000000000ffff0000000000000000ffff0000000000000000ffff000004010401040104010401040104010401040104010401040104010401040104010401040104010401, 0xffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000008020802080208020802080208020802080208020802080208020802080208020802080208020802, 0xffff0000000000000000ffff0000000000000000ffff00000000000011041104110411041104110411041104110411041104110411041104110411041104110411041104, 0xffff22e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e0, 0xffff000000000000ffff0000000000000000ffff0000000000000000ffff000000000000000040084008400840084008400840084008400840084008400840084008400840084008400840084008, 0xffff000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000000080108010801080108010801080108010801080108010801080108010801080108010801080108010]

private theorem input_rows : ∀ i : Fin 640,
    rawInputs.map (bit i) = PEqualNP.Represents.oneEach (samp i).1 (samp i).2 := by
  decide +kernel

private theorem goal_rows : ∀ i : Fin 640, bit i goal = A (samp i).1 (samp i).2 := by
  decide +kernel

private theorem rows_eval (C : Circuit) (hr : PEqualNP.Represents.Represents A C) (i : Fin 640) :
    (C.gates.foldl step (rawInputs.map (bit i))).getD C.output false = bit i goal := by
  rw [input_rows i, goal_rows i]
  exact hr (samp i).1 (samp i).2

private theorem initial_rep : represents rawInputs.toFinset rawInputs := by
  intro u hu
  exact .inr (.inr (List.mem_toFinset.mpr hu))

private theorem get_build (C : Circuit) (hg : Monotone2 C) (hr : PEqualNP.Represents.Represents A C) :
    build basicOps goal C.gates.length rawInputs.toFinset :=
  compile C.gates C.output hg rawInputs rawInputs.toFinset initial_rep (rows_eval C hr)

private theorem extend_live {m n : ℕ} {s : Finset W} (le : m ≤ n) (h : live basicOps goal m s) :
    live basicOps goal n s := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

private theorem inputs_nodup : rawInputs.Nodup := by decide +kernel

private def inDeadList (tbl : BST) (l : List W) : Bool :=
  match l.mapM (fun w => idOf w wireIdTree) with
  | none => false
  | some ids =>
    ids.map wireW == l &&
    ids.all (fun i => decide (i + 1 < 128)) &&
    let s := sortNat ids
    decide (s.length ≤ 12) &&
    bstMem (encode s) tbl

private theorem inDeadList_sound {r : ℕ} {l : List W}
    (h : inDeadList (dead r) l = true) : DeadCode r l.toFinset := by
  unfold inDeadList at h
  cases hm : l.mapM (fun w => idOf w wireIdTree) with
  | none => simp [hm] at h
  | some ids =>
    simp only [hm, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨hmap, hallB⟩, hlen, hmem⟩
    refine ⟨encode (sortNat ids), hmem, ?_⟩
    have hb : ∀ i ∈ sortNat ids, i + 1 < 128 := fun i hi =>
      decide_eq_true_eq.mp (List.all_eq_true.mp hallB i ((mem_sortNat i ids).mp hi))
    rw [decode_encode 12 _ hlen hb]
    rw [← hmap]
    ext u
    simp only [List.mem_toFinset, List.mem_map, mem_sortNat]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem all_front : rawInputs.sublists.all
    (fun l => decide (11 < l.length) || (cuts l != allP) || inDeadList (dead 10) l) = true := by
  decide +kernel

private theorem no_small (C : Circuit) (hm : Monotone2 C) (hs : C.size ≤ 10)
    (hr : PEqualNP.Represents.Represents A C) : False := by
  obtain ⟨S, hsub, hl⟩ := compress (get_build C hm hr)
  have hlK : live basicOps goal 10 S := extend_live hs hl
  let l := rawInputs.filter (fun w => decide (w ∈ S))
  have hlS : l.toFinset = S := by
    ext v
    simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨List.mem_toFinset.mp (hsub h), h⟩
  have hnd : l.Nodup := inputs_nodup.filter _
  have hcard := live_card hlK
  rw [← hlS, List.toFinset_card_of_nodup hnd] at hcard
  have hcut := cuts_full (hlS ▸ hlK)
  have hmem : l ∈ rawInputs.sublists := List.mem_sublists.mpr List.filter_sublist
  have hrow := List.all_eq_true.mp all_front l hmem
  have hlen : decide (11 < l.length) = false := by simp; omega
  have hcutf : (cuts l != allP) = false := by simp [hcut]
  rw [hlen, hcutf] at hrow
  simp only [Bool.false_or] at hrow
  have hdc := inDeadList_sound hrow
  exact dead_sound 10 (le_refl _) S (hlS ▸ hdc) hlK

end PEqualNP.Outside.V_meta_124105__k11_aux

theorem PEqualNP.Outside.V_meta_124105__k11 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 870284744 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 870284744 (6 * i.val + j.val)) C →
  11 ≤ C.size) := by
  refine ⟨?_, ?_⟩
  · exact ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [0, 9] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 2] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [13, 3] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [6, 7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [15, 10] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [16, 11] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [8, 14] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [12, 18] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [14, 4] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [17, 20] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [19, 21] }], output := 22 } : PEqualNP.CircuitLowerBounds.Circuit), by simp [PEqualNP.MetaComplexity.Monotone2], by decide, by decide, by decide +kernel⟩
  · intro C hm _ hr
    by_contra hlt
    exact PEqualNP.Outside.V_meta_124105__k11_aux.no_small C hm (by omega) hr
