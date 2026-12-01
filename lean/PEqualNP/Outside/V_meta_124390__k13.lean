import PEqualNP.Defs
import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_124390__k13_aux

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

private abbrev W := BitVec 126

private def ops (x y : W) : List W := [x &&& y, x ||| y]

private abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

private def sep (x : W) : BitVec 63 := ((x >>> 63) &&& ~~~x).setWidth 63

private def cuts (ws : List W) : BitVec 63 := ws.foldr (fun w v => sep w ||| v) 0

private def allP : BitVec 63 := BitVec.allOnes 63

private def goal : W := (BitVec.allOnes 63) ++ (0 : BitVec 63)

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

private def differs (i : Fin 63) (w : W) : Prop :=
  w.getLsbD (63 + i.val) = true ∧ w.getLsbD i.val = false

private theorem ops_differs (i : Fin 63) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  rcases hz with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases a.getLsbD (63 + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (63 + i.val) <;> cases b.getLsbD i.val <;> simp

private theorem goal_differs : ∀ i : Fin 63, differs i goal := by intro i; unfold differs; revert i; decide +kernel

private theorem cuts_spec (ws : List W) (i : Fin 63) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < 126 := by omega
    simp [sep, i.isLt, differs, hi, Nat.add_comm]

private theorem cuts_full {k : ℕ} {ws : List W} (h : live basicOps goal k ws.toFinset) :
    cuts ws = allP := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 63)[j]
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
  z == 0 || z == BitVec.allOnes 126 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

private def bit (k : Fin 126) (z : W) : Bool := z[k.val]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 126) :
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
    · exact ⟨BitVec.allOnes 126, by simp [possible],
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
  ∀ u ∈ w, u = 0 ∨ u = BitVec.allOnes 126 ∨ u ∈ available

private theorem classify {available : Finset W} {ws : List W} (hw : represents available ws)
    {z : W} (hz : possible ws z) :
    z = 0 ∨ z = BitVec.allOnes 126 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  have lift {t : W} (h : t = 0 ∨ t = BitVec.allOnes 126 ∨ t ∈ available) :
      t = 0 ∨ t = BitVec.allOnes 126 ∨ t ∈ available ∨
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
      · exact False.elim ((by decide +kernel : goal ≠ BitVec.allOnes 126) h)
      · exact h
  | cons g gs ih =>
    obtain ⟨z, hz, hstep⟩ := gate_table w w (fun _ h => h) g (hg g (by simp))
    have fn := ih (fun g' h => hg g' (by simp [h])) (w ++ [z])
    have he' : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, hstep] using he k
    have appendOK (h : z = 0 ∨ z = BitVec.allOnes 126 ∨ z ∈ av) :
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

private def wireArr : WArr :=
  (.b (.b (.b (.b (.b (.b (.b (.l 0x0) (.l 0x0)) (.b (.l 0x0) (.l 0x0))) (.b (.b (.l 0x1ffff8000000ff9d0e8743a1d0e874) (.l 0x0)) (.b (.l 0x0) (.l 0x0)))) (.b (.b (.b (.l 0xff80001ffffc2e170b85c2e170b) (.l 0x0)) (.b (.l 0x0) (.l 0x0))) (.b (.b (.l 0x3ffff007fc01ff0070381c0e070381c0) (.l 0x0)) (.b (.l 0x0) (.l 0x0))))) (.b (.b (.b (.b (.l 0xff8000000000000000000000000) (.l 0x0)) (.b (.l 0x0) (.l 0x0))) (.b (.b (.l 0x3fe00ff803fe00000844221108844221) (.l 0x0)) (.b (.l 0x0) (.l 0x0)))) (.b (.b (.b (.l 0xffffffe000043a1d0e8743a1d0e) (.l 0x0)) (.b (.l 0x0) (.l 0x0))) (.b (.b (.l 0x0) (.l 0x0)) (.b (.l 0x0) (.l 0x0)))))) (.b (.b (.b (.b (.b (.l 0x7fc01ff0030180c06030180c0) (.l 0x0)) (.b (.l 0x0) (.l 0x0))) (.b (.b (.l 0x3fe0000003fe00000844221108844221) (.l 0x0)) (.b (.l 0x0) (.l 0x0)))) (.b (.b (.b (.l 0xffffc01ff003c1e0f0783c1e0f0) (.l 0x0)) (.b (.l 0x0) (.l 0x0))) (.b (.b (.l 0x3ffffff80000000062b158ac562b158a) (.l 0x0)) (.b (.l 0x0) (.l 0x0))))) (.b (.b (.b (.b (.l 0xff80000000042a150a8542a150a) (.l 0x0)) (.b (.l 0x0) (.l 0x0))) (.b (.b (.l 0x3fe00ff803ffffff88c46231188c4623) (.l 0x0)) (.b (.l 0x0) (.l 0x0)))) (.b (.b (.b (.l 0x1ff007fffe00ff870381c0e070381c) (.l 0x0)) (.b (.l 0x0) (.l 0x0))) (.b (.b (.l 0x0) (.l 0x0)) (.b (.l 0x0) (.l 0x0))))))) (.b (.b (.b (.b (.b (.b (.l 0x1ffff80c06030180c0603) (.l 0x0)) (.b (.l 0x0) (.l 0x0))) (.b (.b (.l 0x1ffffffffe00ff870381c0e070381c) (.l 0x0)) (.b (.l 0x0) (.l 0x0)))) (.b (.b (.b (.l 0xffffc01ff0030180c06030180c0) (.l 0x0)) (.b (.l 0x0) (.l 0x0))) (.b (.b (.l 0x3ffffff8000000006030180c06030180) (.l 0x0)) (.b (.l 0x0) (.l 0x0))))) (.b (.b (.b (.b (.l 0xff8000000001c0e070381c0e070) (.l 0x0)) (.b (.l 0x0) (.l 0x0))) (.b (.b (.l 0x3fe00ff803fe00001c4e271389c4e271) (.l 0x0)) (.b (.l 0x0) (.l 0x0)))) (.b (.b (.b (.l 0x1ff000000000ff85028140a0502814) (.l 0x0)) (.b (.l 0x0) (.l 0x0))) (.b (.b (.l 0x0) (.l 0x0)) (.b (.l 0x0) (.l 0x0)))))) (.b (.b (.b (.b (.b (.l 0x7fffe0000030180c06030180c) (.l 0x0)) (.b (.l 0x0) (.l 0x0))) (.b (.b (.l 0x3fe0000003ffffff88c46231188c4623) (.l 0x0)) (.b (.l 0x0) (.l 0x0)))) (.b (.b (.b (.l 0xffffffe0000030180c06030180c) (.l 0x0)) (.b (.l 0x0) (.l 0x0))) (.b (.b (.l 0x3ffffffffc01ff0070381c0e070381c0) (.l 0x0)) (.b (.l 0x0) (.l 0x0))))) (.b (.b (.b (.b (.l 0xff80001ffff80c06030180c0603) (.l 0x0)) (.b (.l 0x0) (.l 0x0))) (.b (.b (.l 0x3ffff000000000006030180c06030180) (.l 0x0)) (.b (.l 0x0) (.l 0x0)))) (.b (.b (.b (.l 0x1ffff8000000ff85028140a0502814) (.l 0x0)) (.b (.l 0x0) (.l 0x0))) (.b (.b (.l 0x0) (.l 0x0)) (.b (.l 0x0) (.l 0x0))))))))

private def wireW (i : ℕ) : W := wGet 7 i wireArr

private inductive IdBST
  | e
  | n (id : ℕ) (l r : IdBST)

private def idOf (x : W) : IdBST → Option ℕ
  | .e => none
  | .n id l r =>
    if x == wireW id then some id
    else if x.toNat < (wireW id).toNat then idOf x l
    else idOf x r

private def wireIdTree : IdBST :=
  (.n 14 (.n 7 (.n 3 (.n 1 (.n 0 .e .e) (.n 2 .e .e)) (.n 5 (.n 4 .e .e) (.n 6 .e .e))) (.n 11 (.n 9 (.n 8 .e .e) (.n 10 .e .e)) (.n 13 (.n 12 .e .e) .e))) (.n 21 (.n 18 (.n 16 (.n 15 .e .e) (.n 17 .e .e)) (.n 20 (.n 19 .e .e) .e)) (.n 25 (.n 23 (.n 22 .e .e) (.n 24 .e .e)) (.n 27 (.n 26 .e .e) .e))))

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
    decide (nxt.length ≤ 11) &&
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
  let ids := decode 11 code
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
  (.n 0x70a12 (.n 0x64b92 .e .e) (.n 0x70b8f .e .e))
private def dead_3 : BST :=
  (.n 0x325c804 (.n 0x3250785 (.n 0x305c903 (.n 0x305c78a (.n 0x305090a .e .e) .e) (.n 0x324c908 .e .e)) (.n 0x325c70c (.n 0x3254902 (.n 0x3250905 .e .e) .e) (.n 0x325c785 .e .e))) (.n 0x385070c (.n 0x384c788 (.n 0x345c783 (.n 0x3450903 .e .e) .e) (.n 0x384c902 .e .e)) (.n 0x3854782 (.n 0x3850804 (.n 0x3850785 .e .e) .e) (.n 0x385c704 .e .e))))
private def dead_4 : BST :=
  (.n 0x19283c385 (.n 0x182e40203 (.n 0x18283c507 (.n 0x182648502 (.n 0x18263c508 (.n 0x3250785 .e .e) (.n 0x182648403 .e .e)) (.n 0x18283c283 (.n 0x18283860a .e .e) (.n 0x18283c505 .e .e))) (.n 0x182a48182 (.n 0x182848283 (.n 0x182840504 .e .e) (.n 0x182a3c502 .e .e)) (.n 0x182e38603 (.n 0x182e38504 .e .e) (.n 0x182e3c283 .e .e)))) (.n 0x192838605 (.n 0x19263c406 (.n 0x19263c282 (.n 0x192638608 .e .e) (.n 0x19263c405 .e .e)) (.n 0x192648282 (.n 0x192640404 .e .e) (.n 0x192838284 .e .e))) (.n 0x19283c283 (.n 0x19283c281 (.n 0x192838606 .e .e) (.n 0x19283c282 .e .e)) (.n 0x19283c305 (.n 0x19283c284 .e .e) .e)))) (.n 0x1a263c403 (.n 0x19284c785 (.n 0x19283c705 (.n 0x19283c587 (.n 0x19283c486 .e .e) (.n 0x19283c686 .e .e)) (.n 0x192840384 (.n 0x192840284 .e .e) (.n 0x192844787 .e .e))) (.n 0x192a40202 (.n 0x192a3c282 (.n 0x192a38602 .e .e) (.n 0x192a3c382 .e .e)) (.n 0x192e38284 (.n 0x192c50787 .e .e) (.n 0x193050785 .e .e)))) (.n 0x1b3250786 (.n 0x1a283c303 (.n 0x1a2838603 (.n 0x1a2648182 .e .e) (.n 0x1a283c283 .e .e)) (.n 0x1a2a3c182 (.n 0x1a2840203 .e .e) (.n 0x1a2e38203 .e .e))) (.n 0x1c2640202 (.n 0x1c2638602 (.n 0x1c2638404 .e .e) (.n 0x1c263c282 .e .e)) (.n 0x1c2a38202 (.n 0x1c2838284 .e .e) .e)))))
private def dead_5_c0 : BST :=
  (.n 0xc141e14181 (.n 0xc131e28382 (.n 0xc131c30502 (.n 0xc131c28404 (.n 0x192838284 (.n 0x19263c282 (.n 0x18283c283 .e .e) .e) (.n 0x19283c386 .e .e)) (.n 0xc131c2c404 (.n 0xc131c28484 .e .e) (.n 0xc131c30403 .e .e))) (.n 0xc131e14182 (.n 0xc131c34502 (.n 0xc131c30582 .e .e) (.n 0xc131c34589 .e .e)) (.n 0xc131e20303 (.n 0xc131e20283 .e .e) (.n 0xc131e28282 .e .e)))) (.n 0xc13223c483 (.n 0xc132220203 (.n 0xc132024203 (.n 0xc132020203 (.n 0xc131e34582 .e .e) .e) (.n 0xc132028202 .e .e)) (.n 0xc132234483 (.n 0xc13222c484 .e .e) (.n 0xc132234582 .e .e))) (.n 0xc141c28384 (.n 0xc141c14203 (.n 0xc132414182 .e .e) (.n 0xc141c28284 .e .e)) (.n 0xc141c30283 (.n 0xc141c2c484 .e .e) (.n 0xc141c30303 .e .e))))) (.n 0xc151e14182 (.n 0xc142014203 (.n 0xc141e24303 (.n 0xc141e18283 (.n 0xc141e14203 (.n 0xc141e14182 .e .e) .e) (.n 0xc141e1c283 .e .e)) (.n 0xc141e34303 (.n 0xc141e2c383 .e .e) (.n 0xc141e38283 .e .e))) (.n 0xc14263c283 (.n 0xc142224203 (.n 0xc14201c203 .e .e) (.n 0xc14223c383 .e .e)) (.n 0xc151c30182 (.n 0xc151c28202 .e .e) (.n 0xc151c34182 .e .e)))) (.n 0xc162234182 (.n 0xc161c34483 (.n 0xc161c2c484 (.n 0xc152010182 (.n 0xc151e1c182 .e .e) .e) (.n 0xc161c30182 .e .e)) (.n 0xc161e34182 (.n 0xc161c34582 .e .e) (.n 0xc162224203 .e .e))) (.n 0xc931c14202 (.n 0xc16283c383 (.n 0xc162838683 .e .e) (.n 0xc171c14203 .e .e)) (.n 0xc931c20304 (.n 0xc931c20284 .e .e) (.n 0xc931c2c484 .e .e))))))
private def dead_5_c1 : BST :=
  (.n 0xc962838384 (.n 0xc941c14203 (.n 0xc931e2c382 (.n 0xc931e14202 (.n 0xc931e14101 (.n 0xc931c34582 (.n 0xc931c30302 .e .e) .e) (.n 0xc931e14182 .e .e)) (.n 0xc931e1c282 (.n 0xc931e18282 .e .e) (.n 0xc931e24302 .e .e))) (.n 0xc93201c202 (.n 0xc931e38282 (.n 0xc931e34302 .e .e) (.n 0xc932014202 .e .e)) (.n 0xc941c14201 (.n 0xc93223c382 .e .e) (.n 0xc941c14202 .e .e)))) (.n 0xc941e1c304 (.n 0xc941c34304 (.n 0xc941c24304 (.n 0xc941c1c284 (.n 0xc941c18284 .e .e) .e) (.n 0xc941c2c384 .e .e)) (.n 0xc941e1c302 (.n 0xc941e1c301 .e .e) (.n 0xc941e1c303 .e .e))) (.n 0xc94263c386 (.n 0xc942238384 (.n 0xc941e38386 .e .e) (.n 0xc942638284 .e .e)) (.n 0xc951c1c202 (.n 0xc951c14202 .e .e) (.n 0xc96263c382 .e .e))))) (.n 0xd932224203 (.n 0xd132210182 (.n 0xd131c30182 (.n 0xc98283c386 (.n 0xc982838284 (.n 0xc98263c282 .e .e) .e) (.n 0xd131c20203 .e .e)) (.n 0xd131e18182 (.n 0xd131e14182 .e .e) (.n 0xd132010182 .e .e))) (.n 0xd161c10182 (.n 0xd141c18203 (.n 0xd141c14203 .e .e) (.n 0xd151c10182 .e .e)) (.n 0xd931c34582 (.n 0xd931c2c484 .e .e) (.n 0xd932010182 .e .e)))) (.n 0xd962210182 (.n 0xd951c10182 (.n 0xd932234182 (.n 0xd93222c202 .e .e) (.n 0xd93223c182 .e .e)) (.n 0xd961c2c202 (.n 0xd961c24203 .e .e) (.n 0xd961c34182 .e .e))) (.n 0xd992644202 (.n 0xd98283c303 (.n 0xd962838203 .e .e) (.n 0xd99263c302 .e .e)) (.n 0xd992c38202 (.n 0xd992838304 .e .e) (.n 0xe131c14202 .e .e))))))
private def dead_5 : BST :=
  (.n 0xc931c30282 dead_5_c0 dead_5_c1)
private def dead_6_c0 : BST :=
  (.n 0x6098f0a0c101 (.n 0x6098e1414202 (.n 0xc931e1c302 (.n 0xc141c14203 (.n 0xc131e14182 (.n 0xc131c34582 (.n 0xc131c2c484 .e .e) .e) (.n 0xc132224203 .e .e)) (.n 0xc161c34182 (.n 0xc141e1c303 .e .e) (.n 0xc931c14202 .e .e))) (.n 0x6098e0a10182 (.n 0xd932210182 (.n 0xc941c1c304 .e .e) (.n 0xd961c10182 .e .e)) (.n 0x6098e1018203 (.n 0x6098e1014203 .e .e) (.n 0x6098e1214203 .e .e)))) (.n 0x6098e1818182 (.n 0x6098e1624203 (.n 0x6098e1624201 (.n 0x6098e1614202 (.n 0x6098e141c202 .e .e) .e) (.n 0x6098e1624202 .e .e)) (.n 0x6098e1624384 (.n 0x6098e1624304 .e .e) (.n 0x6098e1814182 .e .e))) (.n 0x6098e1a2c182 (.n 0x6098e1a24303 (.n 0x6098e1a14182 .e .e) (.n 0x6098e1a2c101 .e .e)) (.n 0x6098e1a2c302 (.n 0x6098e1a2c202 .e .e) (.n 0x6098e1a2c382 .e .e))))) (.n 0x60991161c202 (.n 0x6098f1c24303 (.n 0x6098f161c182 (.n 0x6098f0e14182 (.n 0x6098f0c14182 (.n 0x6098f0a10182 .e .e) .e) (.n 0x6098f1218182 .e .e)) (.n 0x6098f1a18182 (.n 0x6098f161c202 .e .e) (.n 0x6098f1c14182 .e .e))) (.n 0x609911210181 (.n 0x609900e10182 (.n 0x609900a10182 .e .e) (.n 0x609910a10182 .e .e)) (.n 0x609911218203 (.n 0x609911210182 .e .e) (.n 0x60991121c203 .e .e)))) (.n 0x60a0e0e14203 (.n 0x609911e1c182 (.n 0x609911a1c182 (.n 0x609911a18182 .e .e) (.n 0x609911c24203 .e .e)) (.n 0x60a0e0a10182 (.n 0x60a0e0a10181 .e .e) (.n 0x60a0e0c14203 .e .e))) (.n 0x60a0e1a18203 (.n 0x60a0e161c202 (.n 0x60a0e1218203 .e .e) (.n 0x60a0e161c203 .e .e)) (.n 0x60a0f0e18182 (.n 0x60a0f0e18181 .e .e) (.n 0x60a0f0e18203 .e .e))))))
private def dead_6_c1 : BST :=
  (.n 0x649911c1c202 (.n 0x60b110e10182 (.n 0x60b0e1218203 (.n 0x60a131e1c303 (.n 0x60a131c14203 (.n 0x60a111c1c203 (.n 0x60a110e10182 .e .e) .e) (.n 0x60a131c34303 .e .e)) (.n 0x60a8e0e10182 (.n 0x60a8e0a10182 .e .e) (.n 0x60b0e0a10182 .e .e))) (.n 0x60b0e1a10182 (.n 0x60b0e161c202 (.n 0x60b0e121c203 .e .e) (.n 0x60b0e1a0c101 .e .e)) (.n 0x60b0e1a1c182 (.n 0x60b0e1a18182 .e .e) (.n 0x60b0f0e10182 .e .e)))) (.n 0x6498e1218203 (.n 0x6498e0a10182 (.n 0x60b141c1c203 (.n 0x60b131e1c182 (.n 0x60b131c34182 .e .e) .e) (.n 0x6498e0a10101 .e .e)) (.n 0x6498e0e14202 (.n 0x6498e0c14202 .e .e) (.n 0x6498e1218202 .e .e))) (.n 0x6498f0e18101 (.n 0x6498e1a18182 (.n 0x6498e161c202 .e .e) (.n 0x6498e1a18202 .e .e)) (.n 0x6498f0e18202 (.n 0x6498f0e18182 .e .e) (.n 0x6498f1c1c302 .e .e))))) (.n 0x6c98e1a18182 (.n 0x64c141c1c304 (.n 0x64b131c1c202 (.n 0x64a0e0e18203 (.n 0x64a0e0e18202 (.n 0x64a0e0e18201 .e .e) .e) (.n 0x64a131c1c304 .e .e)) (.n 0x64c131e1c302 (.n 0x64c131c14202 .e .e) (.n 0x64c13221c202 .e .e))) (.n 0x6c98e0a10182 (.n 0x6898e0a10182 (.n 0x64c161c1c202 .e .e) (.n 0x6898e0c10182 .e .e)) (.n 0x6c98e1618202 (.n 0x6c98e1218203 .e .e) (.n 0x6c98e161c202 .e .e)))) (.n 0x6cb0e0c10182 (.n 0x6c9910e10182 (.n 0x6c991080c101 (.n 0x6c98f1c18182 .e .e) (.n 0x6c9910c10182 .e .e)) (.n 0x6ca131c18203 (.n 0x6c9911c10182 .e .e) (.n 0x6cb0e080c101 .e .e))) (.n 0x6cc132210182 (.n 0x6cb131c10182 (.n 0x6cb0e0e10182 .e .e) (.n 0x6cc131e18182 .e .e)) (.n 0x6cc161c10182 (.n 0x6cc141c18203 .e .e) (.n 0x6cc931c18202 .e .e))))))
private def dead_6 : BST :=
  (.n 0x60a0f1c1c303 dead_6_c0 dead_6_c1)
private def dead_7 : BST :=
  (.n 0x304c70d0c10182 (.n 0x304c705080c101 (.n 0x609910e10182 (.n 0x6098e161c202 (.n 0x6098e1218203 (.n 0x6098e0a10182 .e .e) .e) (.n 0x6098f0e18182 (.n 0x6098e1a18182 .e .e) .e)) (.n 0x6498e0e18202 (.n 0x60b0e0e10182 (.n 0x60a0e0e18203 .e .e) .e) (.n 0x6c98e0c10182 .e .e))) (.n 0x304c7090e18203 (.n 0x304c7090c10181 (.n 0x304c7070a10182 (.n 0x304c7060a10182 .e .e) .e) (.n 0x304c7090c10182 .e .e)) (.n 0x304c70b0e18202 (.n 0x304c70b0e10182 (.n 0x304c70b0e10101 .e .e) .e) (.n 0x304c70d0c0c101 .e .e)))) (.n 0x305098e0e18203 (.n 0x304c887080c101 (.n 0x304c7870c10182 (.n 0x304c7870c0c101 (.n 0x304c70d0e18182 .e .e) .e) (.n 0x304c78e0e18182 .e .e)) (.n 0x30507070c10181 (.n 0x304c88e0e10182 (.n 0x304c8870c10182 .e .e) .e) (.n 0x30507070c10182 .e .e))) (.n 0x324c7070c10182 (.n 0x305898e0e10182 (.n 0x30587070c10182 (.n 0x3058707080c101 .e .e) .e) (.n 0x324c7070c10101 .e .e)) (.n 0x364c7070c10182 (.n 0x364c706080c101 (.n 0x326098e0e18202 .e .e) .e) (.n 0x366098e0c10182 .e .e)))))
private def dead_8 : BST :=
  (.n 0x182638386080c101 (.n 0x304c7070c10182 .e .e) .e)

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
  | _ => .e

private theorem hvalid_0 : allBST (checkState dead_0 0) dead_1 = true := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_1 : allBST (checkState dead_1 1) dead_2 = true := by
  decide +kernel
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
private theorem hvalid_4 : allBST (checkState dead_4 4) dead_5 = true := by
  simp only [dead_5, allBST, hvalid_4_c0, hvalid_4_c1, Bool.and_true]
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
private theorem hvalid_5 : allBST (checkState dead_5 5) dead_6 = true := by
  simp only [dead_6, allBST, hvalid_5_c0, hvalid_5_c1, Bool.and_true]
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6 : allBST (checkState dead_6 6) dead_7 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_7 : allBST (checkState dead_7 7) dead_8 = true := by
  decide +kernel

private theorem hvalid_all (r : ℕ) (hr : r < 8) :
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
  | n + 8 => omega

private def DeadCode (r : ℕ) (S : Finset W) : Prop :=
  ∃ code : ℕ, bstMem code (dead r) = true ∧ ((decode 11 code).map wireW).toFinset = S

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
    rw [decode_encode 11 _ hlen hball]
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

private theorem dead_sound : ∀ r ≤ 8, ∀ S : Finset W, DeadCode r S → ¬ live basicOps goal r S := by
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
    set ids := decode 11 code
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
  fun (u : Fin 6) (v : Fin 6) => (11832392101 : ℕ).testBit (6 * u.val + v.val)

private def posL : List (Fin 6 × Fin 6) := [(0, 0), (0, 2), (1, 1), (1, 2), (3, 4), (5, 0), (5, 1)]

private def negL : List (Fin 6 × Fin 6) := [(0, 1), (0, 4), (1, 0), (1, 4), (3, 0), (3, 1), (3, 2), (5, 2), (5, 4)]

private def samp (i : Fin 126) : Fin 6 × Fin 6 :=
  if i.val < 63 then negL.getD (i.val % 9) (0, 0)
  else posL.getD ((i.val - 63) / 9) (0, 0)

private def rawInputs : List W := [0x1ffff80c06030180c0603, 0x7fffe0000030180c06030180c, 0x0, 0xff8000000001c0e070381c0e070, 0x3ffff000000000006030180c06030180, 0x1ff000000000ff85028140a0502814, 0x3fe0000003fe00000844221108844221, 0x7fc01ff0030180c06030180c0, 0xff80000000042a150a8542a150a]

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
    decide (s.length ≤ 11) &&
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
    rw [decode_encode 11 _ hlen hb]
    rw [← hmap]
    ext u
    simp only [List.mem_toFinset, List.mem_map, mem_sortNat]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem all_front : rawInputs.sublists.all
    (fun l => decide (9 < l.length) || (cuts l != allP) || inDeadList (dead 8) l) = true := by
  decide +kernel

section Big

private abbrev WB := BitVec 134

private def opsB (x y : WB) : List WB := [x &&& y, x ||| y]

private abbrev basicOpsB (a b : WB) : Finset WB := (opsB a b).toFinset

private def goalB : WB := 0x2abfffffffffffffff8000000000000000#134

private def possibleB (w : List WB) (z : WB) : Bool :=
  z == 0 || z == BitVec.allOnes 134 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

private def bitB (k : Fin 134) (z : WB) : Bool := z[k.val]

private theorem read_bitB (w : List WB) (i : ℕ) (k : Fin 134) :
    (w.map (bitB k)).getD i false = bitB k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bitB]

private theorem read_wireB (w : List WB) (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ w := by
  by_cases h : i < w.length
  · exact Or.inr (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt h)]

private theorem atomB {ws : List WB} {x : WB} (hx : x = 0 ∨ x ∈ ws) : possibleB ws x := by
  rcases hx with rfl | hx
  · simp [possibleB]
  · simp only [possibleB, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    exact .inr ⟨x, hx, .inl rfl⟩

private theorem pairB {ws : List WB} {x y : WB} (hx : x = 0 ∨ x ∈ ws) (hy : y = 0 ∨ y ∈ ws) :
    possibleB ws (x &&& y) ∧ possibleB ws (x ||| y) := by
  rcases hx with rfl | hx
  · simpa [possibleB] using atomB hy
  rcases hy with rfl | hy
  · simpa [possibleB] using atomB (.inr hx)
  · simp only [possibleB, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    constructor
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inl rfl⟩⟩
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inr rfl⟩⟩

set_option maxRecDepth 2000 in
private theorem gate_tableB (w ws : List WB) (hw : w ⊆ ws) (g : Gate) (hg : legal g) :
    ∃ z, possibleB ws z ∧ ∀ k, step (w.map (bitB k)) g = (w ++ [z]).map (bitB k) := by
  have mem (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ ws :=
    (read_wireB w i).imp_right (fun h => hw h)
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at hlen
  cases args with
  | nil =>
    rcases hop with rfl | rfl
    · exact ⟨BitVec.allOnes 134, by simp [possibleB],
        by intro k; simp only [step, GateOp.eval, List.map_append, List.map_cons, List.map_nil, List.all_nil, bitB, BitVec.getElem_allOnes]⟩
    · exact ⟨0, by simp [possibleB], by simp [step, GateOp.eval, bitB]⟩
  | cons i tail =>
    cases tail with
    | nil =>
      rcases hop with rfl | rfl
      · exact ⟨_, atomB (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bitB]; simp [GateOp.eval]⟩
      · exact ⟨_, atomB (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bitB]; simp [GateOp.eval]⟩
    | cons j tail =>
      cases tail with
      | cons => simp at hlen
      | nil =>
        rcases hop with rfl | rfl
        · exact ⟨_, (pairB (mem i) (mem j)).1,
            by simp only [step, List.map_cons, List.map_nil, read_bitB]; simp [GateOp.eval, bitB]⟩
        · exact ⟨_, (pairB (mem i) (mem j)).2,
            by simp only [step, List.map_cons, List.map_nil, read_bitB]; simp [GateOp.eval, bitB]⟩

private def representsB (available : Finset WB) (w : List WB) : Prop :=
  ∀ u ∈ w, u = 0 ∨ u = BitVec.allOnes 134 ∨ u ∈ available

private theorem classifyB {available : Finset WB} {ws : List WB} (hw : representsB available ws)
    {z : WB} (hz : possibleB ws z) :
    z = 0 ∨ z = BitVec.allOnes 134 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOpsB a b := by
  have lift {t : WB} (h : t = 0 ∨ t = BitVec.allOnes 134 ∨ t ∈ available) :
      t = 0 ∨ t = BitVec.allOnes 134 ∨ t ∈ available ∨
        ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ t ∈ basicOpsB a b :=
    h.imp_right (Or.imp_right Or.inl)
  simp only [possibleB, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hz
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
    · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by simp [basicOpsB, opsB]⟩))
  · subst z
    rcases hw _ hx with rfl | rfl | hu
    · rw [show (0 : WB) ||| y = y by ext i hi; simp]; exact lift (hw _ hy)
    · right; left; exact BitVec.allOnes_or
    rcases hw _ hy with rfl | rfl | hv
    · rw [show x ||| (0 : WB) = x by ext i hi; simp]; exact .inr (.inr (.inl hu))
    · right; left; exact BitVec.or_allOnes
    by_cases h : x = y
    · subst h; rw [BitVec.or_self]; exact .inr (.inr (.inl hu))
    · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by simp [basicOpsB, opsB]⟩))

private theorem compileB (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List WB) (av : Finset WB) (hw : representsB av w)
    (he : ∀ k, (gs.foldl step (w.map (bitB k))).getD out false = bitB k goalB) :
    build basicOpsB goalB gs.length av := by
  induction gs generalizing w av with
  | nil =>
    have hval : w.getD out 0 = goalB := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bitB, bitB] using he ⟨i, hi⟩
    have hr := read_wireB w out
    rw [hval] at hr
    rcases hr with hz | hm
    · exact False.elim ((by decide +kernel : goalB ≠ (0 : WB)) hz)
    · rcases hw _ hm with h | h | h
      · exact False.elim ((by decide +kernel : goalB ≠ (0 : WB)) h)
      · exact False.elim ((by decide +kernel : goalB ≠ BitVec.allOnes 134) h)
      · exact h
  | cons g gs ih =>
    obtain ⟨z, hz, hstep⟩ := gate_tableB w w (fun _ h => h) g (hg g (by simp))
    have fn := ih (fun g' h => hg g' (by simp [h])) (w ++ [z])
    have he' : ∀ k, (gs.foldl step ((w ++ [z]).map (bitB k))).getD out false = bitB k goalB := by
      intro k; simpa only [List.foldl_cons, hstep] using he k
    have appendOK (h : z = 0 ∨ z = BitVec.allOnes 134 ∨ z ∈ av) :
        representsB av (w ++ [z]) := by
      intro u hu
      rcases List.mem_append.mp hu with old | fresh
      · exact hw _ old
      · have eq : u = z := List.mem_singleton.mp fresh
        exact eq ▸ h
    rcases classifyB hw hz with h | h | h | ⟨a, ha, b, hb, hab, hop⟩
    · exact Or.inl (fn av (appendOK (.inl h)) he')
    · exact Or.inl (fn av (appendOK (.inr (.inl h))) he')
    · exact Or.inl (fn av (appendOK (.inr (.inr h))) he')
    · refine Or.inr ⟨a, ha, b, hb, hab, z, hop, fn (insert z av) ?_ he'⟩
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact (hw _ hu).imp_right (Or.imp_right (Finset.mem_insert_of_mem ·))
      · simp_all

private def wl : List (Fin 6 × Fin 6) := [(1, 0), (2, 0), (1, 0), (4, 0), (5, 2), (5, 3), (0, 1), (0, 5)]

private def sampB (i : Fin 134) : Fin 6 × Fin 6 :=
  if i.val < 63 then negL.getD (i.val % 9) (0, 0)
  else if i.val < 126 then posL.getD ((i.val - 63) / 9) (0, 0)
  else wl.getD (i.val - 126) (0, 0)

private def rawInputsB : List WB := [0x30000000000001ffff80c06030180c0603#134, 0x140000007fffe0000030180c06030180c#134, 0x80000000000000000000000000000000#134, 0xff8000000001c0e070381c0e070#134, 0x200000000000000000000000000000000#134, 0xc3ffff000000000006030180c06030180#134, 0x3c01ff000000000ff85028140a0502814#134, 0x103fe0000003fe00000844221108844221#134, 0x400000007fc01ff0030180c06030180c0#134, 0x800000000000000000000000000000000#134, 0xff80000000042a150a8542a150a#134, 0x2000000000000000000000000000000000#134]

private theorem input_rowsB : ∀ i : Fin 134,
    rawInputsB.map (bitB i) = PEqualNP.Represents.oneEach (sampB i).1 (sampB i).2 := by
  decide +kernel

private theorem goal_rowsB : ∀ i : Fin 134, bitB i goalB = A (sampB i).1 (sampB i).2 := by
  decide +kernel

private theorem rows_evalB (C : Circuit) (hr : PEqualNP.Represents.Represents A C) (i : Fin 134) :
    (C.gates.foldl step (rawInputsB.map (bitB i))).getD C.output false = bitB i goalB := by
  rw [input_rowsB i, goal_rowsB i]
  exact hr (sampB i).1 (sampB i).2

private theorem initial_repB : representsB rawInputsB.toFinset rawInputsB := by
  intro u hu
  exact .inr (.inr (List.mem_toFinset.mpr hu))

private theorem get_buildB (C : Circuit) (hg : Monotone2 C) (hr : PEqualNP.Represents.Represents A C) :
    build basicOpsB goalB C.gates.length rawInputsB.toFinset :=
  compileB C.gates C.output hg rawInputsB rawInputsB.toFinset initial_repB (rows_evalB C hr)
end Big

section Chain

variable {α β : Type} [DecidableEq α] [DecidableEq β]

private theorem build_ext {ops : α → α → Finset α} {goal : α} {m n : ℕ} {s : Finset α}
    (le : m ≤ n) (h : build ops goal m s) : build ops goal n s := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

private theorem build_map {ops : α → α → Finset α} {opsB : β → β → Finset β} {g : α} {gB : β}
    (f : α → β) (hf : ∀ a b, ∀ z ∈ ops a b, f z ∈ opsB (f a) (f b))
    (hidem : ∀ x, ∀ z ∈ opsB x x, z = x) (hg : f g = gB) :
    ∀ {k : ℕ} {av : Finset α}, build ops g k av → build opsB gB k (av.image f) := by
  intro k
  induction k with
  | zero =>
    intro av h
    change g ∈ av at h
    change gB ∈ av.image f
    rw [← hg]
    exact Finset.mem_image_of_mem f h
  | succ k ih =>
    intro av h
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · have t := ih tail
      rw [Finset.image_insert] at t
      by_cases he : f a = f b
      · have hx := hf a b z hz
        rw [he] at hx
        have hz' : f z = f b := hidem _ _ hx
        have hmem : f z ∈ av.image f := by rw [hz']; exact Finset.mem_image_of_mem f hb
        rw [Finset.insert_eq_of_mem hmem] at t
        exact Or.inl t
      · exact Or.inr ⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb, he,
          f z, hf a b z hz, t⟩

private theorem build_del {ops : α → α → Finset α} {opsB : β → β → Finset β} {g : α} {gB : β}
    (f : α → β) (hf : ∀ a b, ∀ z ∈ ops a b, f z ∈ opsB (f a) (f b))
    (hidem : ∀ x, ∀ z ∈ opsB x x, z = x) (hg : f g = gB)
    (D : α → Prop) (hD : D g) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    (r : α) (hr : ∀ b, ∀ z ∈ ops r b, f z = f r ∨ f z = f b)
    (hr' : ∀ b, ∀ z ∈ ops b r, f z = f r ∨ f z = f b) :
    ∀ (k : ℕ) (av : Finset α), (∀ a ∈ av, D a → a = r) →
      build ops g (k + 1) av → build opsB gB k (av.image f) := by
  have absorb : ∀ av : Finset α, (∀ a ∈ av, D a → a = r) → ∀ a ∈ av, ∀ b ∈ av, ∀ z ∈ ops a b, D z →
      (insert z av).image f = av.image f := by
    intro av hinv a ha b hb z hz hDz
    rw [Finset.image_insert]
    apply Finset.insert_eq_of_mem
    rcases hops a b z hz hDz with hDa | hDb
    · have e := hinv a ha hDa
      subst e
      rcases hr b z hz with e | e <;> rw [e]
      · exact Finset.mem_image_of_mem f ha
      · exact Finset.mem_image_of_mem f hb
    · have e := hinv b hb hDb
      subst e
      rcases hr' a z hz with e | e <;> rw [e]
      · exact Finset.mem_image_of_mem f hb
      · exact Finset.mem_image_of_mem f ha
  intro k
  induction k with
  | zero =>
    intro av hinv h
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · exact build_map f hf hidem hg skip
    · by_cases hDz : D z
      · have t := build_map f hf hidem hg tail
        rwa [absorb av hinv a ha b hb z hz hDz] at t
      · change g ∈ insert z av at tail
        change gB ∈ av.image f
        rcases Finset.mem_insert.mp tail with e | e
        · exact absurd (by rw [← e]; exact hD) hDz
        · rw [← hg]
          exact Finset.mem_image_of_mem f e
  | succ k ih =>
    intro av hinv h
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · exact Or.inl (ih av hinv skip)
    · by_cases hDz : D z
      · have t := build_map f hf hidem hg tail
        rwa [absorb av hinv a ha b hb z hz hDz] at t
      · have hinv' : ∀ x ∈ insert z av, D x → x = r := by
          intro x hx hDx
          rcases Finset.mem_insert.mp hx with e | e
          · exact absurd (by rw [← e]; exact hDx) hDz
          · exact hinv x e hDx
        have t := ih (insert z av) hinv' tail
        rw [Finset.image_insert] at t
        by_cases he : f a = f b
        · have hx := hf a b z hz
          rw [he] at hx
          have hz' : f z = f b := hidem _ _ hx
          have hmem : f z ∈ av.image f := by rw [hz']; exact Finset.mem_image_of_mem f hb
          rw [Finset.insert_eq_of_mem hmem] at t
          exact Or.inl t
        · exact Or.inr ⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb, he,
            f z, hf a b z hz, t⟩

end Chain

private def cutB (hi lo : ℕ) (x : WB) : Bool := x.getLsbD hi && !x.getLsbD lo

private theorem cut_ops (hi lo : ℕ) : ∀ a b : WB, ∀ z ∈ basicOpsB a b,
    cutB hi lo z = true → cutB hi lo a = true ∨ cutB hi lo b = true := by
  intro a b z hz h
  simp only [basicOpsB, opsB, List.mem_toFinset, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl <;> simp only [cutB, BitVec.getLsbD_and, BitVec.getLsbD_or] at h ⊢ <;>
    revert h <;> generalize a.getLsbD hi = p <;> generalize a.getLsbD lo = q <;>
    generalize b.getLsbD hi = u <;> generalize b.getLsbD lo = v <;> revert p q u v <;> decide

private theorem mask_hom (m : WB) : ∀ a b : WB, ∀ z ∈ basicOpsB a b, z &&& m ∈ basicOpsB (a &&& m) (b &&& m) := by
  intro a b z hz
  simp only [basicOpsB, opsB, List.mem_toFinset, List.mem_cons, List.mem_nil_iff, or_false] at hz ⊢
  rcases hz with rfl | rfl
  · left
    ext i hi
    simp only [BitVec.getElem_and]
    generalize a[i] = p; generalize b[i] = q; generalize m[i] = s
    revert p q s; decide
  · right
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_or]
    generalize a[i] = p; generalize b[i] = q; generalize m[i] = s
    revert p q s; decide

private theorem mask_absorb (m r : WB) (h0 : r &&& m = 0) :
    ∀ b : WB, ∀ z ∈ basicOpsB r b, z &&& m = r &&& m ∨ z &&& m = b &&& m := by
  intro b z hz
  have e : ∀ i (hi : i < 134), (r[i] && m[i]) = false := fun i hi => by
    have := congrArg (fun x : WB => x[i]'hi) h0
    simpa using this
  simp only [basicOpsB, opsB, List.mem_toFinset, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl
  · left
    ext i hi
    have := e i hi
    simp only [BitVec.getElem_and] at this ⊢
    revert this
    generalize r[i] = p; generalize b[i] = q; generalize m[i] = s
    revert p q s; decide
  · right
    ext i hi
    have := e i hi
    simp only [BitVec.getElem_and, BitVec.getElem_or] at this ⊢
    revert this
    generalize r[i] = p; generalize b[i] = q; generalize m[i] = s
    revert p q s; decide

private theorem mask_absorb2 (m r : WB) (h0 : r &&& m = 0) :
    ∀ b : WB, ∀ z ∈ basicOpsB b r, z &&& m = r &&& m ∨ z &&& m = b &&& m := by
  intro b z hz
  have e : ∀ i (hi : i < 134), (r[i] && m[i]) = false := fun i hi => by
    have := congrArg (fun x : WB => x[i]'hi) h0
    simpa using this
  simp only [basicOpsB, opsB, List.mem_toFinset, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl
  · left
    ext i hi
    have := e i hi
    simp only [BitVec.getElem_and] at this ⊢
    revert this
    generalize r[i] = p; generalize b[i] = q; generalize m[i] = s
    revert p q s; decide
  · right
    ext i hi
    have := e i hi
    simp only [BitVec.getElem_and, BitVec.getElem_or] at this ⊢
    revert this
    generalize r[i] = p; generalize b[i] = q; generalize m[i] = s
    revert p q s; decide

private theorem idemB : ∀ x : WB, ∀ z ∈ basicOpsB x x, z = x := by
  intro x z hz
  simp only [basicOpsB, opsB, List.mem_toFinset, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl <;> simp

private theorem idemW : ∀ x : W, ∀ z ∈ basicOps x x, z = x := by
  intro x z hz
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl <;> simp

private theorem setw_hom : ∀ a b : WB, ∀ z ∈ basicOpsB a b,
    z.setWidth 126 ∈ basicOps (a.setWidth 126) (b.setWidth 126) := by
  intro a b z hz
  simp only [basicOpsB, opsB, basicOps, ops, List.mem_toFinset, List.mem_cons, List.mem_nil_iff,
    or_false] at hz ⊢
  rcases hz with rfl | rfl
  · left
    ext i hi
    simp [BitVec.getElem_setWidth]
  · right
    ext i hi
    simp [BitVec.getElem_setWidth]

private def m1 : WB := 0x3f3fffffffffffffffffffffffffffffff#134
private def G1 (x : WB) : WB := (x) &&& m1

private def m2 : WB := 0x3c3fffffffffffffffffffffffffffffff#134
private def G2 (x : WB) : WB := (G1 x) &&& m2

private def m3 : WB := 0x303fffffffffffffffffffffffffffffff#134
private def G3 (x : WB) : WB := (G2 x) &&& m3

private def m4 : WB := 0x3fffffffffffffffffffffffffffffff#134
private def G4 (x : WB) : WB := (G3 x) &&& m4

private def toLeaf (x : WB) : W := (G4 x).setWidth 126

set_option maxRecDepth 8000 in
private theorem inv1 : rawInputsB.all (fun y => !(cutB 127 126 (y)) || decide (y = (rawInputsB.getD 2 0))) = true := by decide +kernel
private theorem zero1 : (rawInputsB.getD 2 0) &&& m1 = 0 := by decide +kernel
private theorem goalcut1 : cutB 127 126 (goalB) = true := by decide +kernel

set_option maxRecDepth 8000 in
private theorem inv2 : rawInputsB.all (fun y => !(cutB 129 128 (G1 y)) || decide (G1 y = (G1 (rawInputsB.getD 4 0)))) = true := by decide +kernel
private theorem zero2 : (G1 (rawInputsB.getD 4 0)) &&& m2 = 0 := by decide +kernel
private theorem goalcut2 : cutB 129 128 (G1 goalB) = true := by decide +kernel

set_option maxRecDepth 8000 in
private theorem inv3 : rawInputsB.all (fun y => !(cutB 131 130 (G2 y)) || decide (G2 y = (G2 (rawInputsB.getD 9 0)))) = true := by decide +kernel
private theorem zero3 : (G2 (rawInputsB.getD 9 0)) &&& m3 = 0 := by decide +kernel
private theorem goalcut3 : cutB 131 130 (G2 goalB) = true := by decide +kernel

set_option maxRecDepth 8000 in
private theorem inv4 : rawInputsB.all (fun y => !(cutB 133 132 (G3 y)) || decide (G3 y = (G3 (rawInputsB.getD 11 0)))) = true := by decide +kernel
private theorem zero4 : (G3 (rawInputsB.getD 11 0)) &&& m4 = 0 := by decide +kernel
private theorem goalcut4 : cutB 133 132 (G3 goalB) = true := by decide +kernel

set_option maxRecDepth 8000 in
private theorem leaf_inputs : rawInputsB.all (fun y => decide (toLeaf y ∈ rawInputs)) = true := by decide +kernel
private theorem leaf_goal : (G4 goalB).setWidth 126 = goal := by decide +kernel

private theorem chain_build (C : Circuit) (hm : Monotone2 C) (hr : PEqualNP.Represents.Represents A C)
    (hs : C.size ≤ 12) : build basicOps goal 8 (rawInputsB.toFinset.image toLeaf) := by
  have h0 : build basicOpsB goalB 12 rawInputsB.toFinset := build_ext hs (get_buildB C hm hr)
  have h1 : build basicOpsB (G1 goalB) 11 (rawInputsB.toFinset.image G1) := by
    have hinv : ∀ a ∈ rawInputsB.toFinset, cutB 127 126 a = true → a = ((rawInputsB.getD 2 0)) := by
      intro a ha hc
      have hy := List.all_eq_true.mp inv1 a (List.mem_toFinset.mp ha)
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hy
      rcases hy with h | h
      · rw [hc] at h; exact absurd h (by decide)
      · exact h
    have := build_del (fun x : WB => x &&& m1) (mask_hom m1) idemB rfl
      (fun x => cutB 127 126 x = true) goalcut1 (cut_ops 127 126) _
      (mask_absorb m1 _ zero1) (mask_absorb2 m1 _ zero1) 11 _ hinv h0
    exact this
  have h2 : build basicOpsB (G2 goalB) 10 (rawInputsB.toFinset.image G2) := by
    have hinv : ∀ a ∈ (rawInputsB.toFinset.image G1), cutB 129 128 a = true → a = (G1 (rawInputsB.getD 4 0)) := by
      intro a ha hc
      obtain ⟨y, hy0, rfl⟩ := Finset.mem_image.mp ha
      have hy := List.all_eq_true.mp inv2 y (List.mem_toFinset.mp hy0)
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hy
      rcases hy with h | h
      · rw [hc] at h; exact absurd h (by decide)
      · exact h
    have := build_del (fun x : WB => x &&& m2) (mask_hom m2) idemB rfl
      (fun x => cutB 129 128 x = true) goalcut2 (cut_ops 129 128) _
      (mask_absorb m2 _ zero2) (mask_absorb2 m2 _ zero2) 10 _ hinv h1
    rw [Finset.image_image] at this
    exact this
  have h3 : build basicOpsB (G3 goalB) 9 (rawInputsB.toFinset.image G3) := by
    have hinv : ∀ a ∈ (rawInputsB.toFinset.image G2), cutB 131 130 a = true → a = (G2 (rawInputsB.getD 9 0)) := by
      intro a ha hc
      obtain ⟨y, hy0, rfl⟩ := Finset.mem_image.mp ha
      have hy := List.all_eq_true.mp inv3 y (List.mem_toFinset.mp hy0)
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hy
      rcases hy with h | h
      · rw [hc] at h; exact absurd h (by decide)
      · exact h
    have := build_del (fun x : WB => x &&& m3) (mask_hom m3) idemB rfl
      (fun x => cutB 131 130 x = true) goalcut3 (cut_ops 131 130) _
      (mask_absorb m3 _ zero3) (mask_absorb2 m3 _ zero3) 9 _ hinv h2
    rw [Finset.image_image] at this
    exact this
  have h4 : build basicOpsB (G4 goalB) 8 (rawInputsB.toFinset.image G4) := by
    have hinv : ∀ a ∈ (rawInputsB.toFinset.image G3), cutB 133 132 a = true → a = (G3 (rawInputsB.getD 11 0)) := by
      intro a ha hc
      obtain ⟨y, hy0, rfl⟩ := Finset.mem_image.mp ha
      have hy := List.all_eq_true.mp inv4 y (List.mem_toFinset.mp hy0)
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hy
      rcases hy with h | h
      · rw [hc] at h; exact absurd h (by decide)
      · exact h
    have := build_del (fun x : WB => x &&& m4) (mask_hom m4) idemB rfl
      (fun x => cutB 133 132 x = true) goalcut4 (cut_ops 133 132) _
      (mask_absorb m4 _ zero4) (mask_absorb2 m4 _ zero4) 8 _ hinv h3
    rw [Finset.image_image] at this
    exact this
  have hF := build_map (fun x : WB => x.setWidth 126) setw_hom idemW leaf_goal h4
  rw [Finset.image_image] at hF
  exact hF

private theorem no_small (C : Circuit) (hm : Monotone2 C) (hs : C.size ≤ 12)
    (hr : PEqualNP.Represents.Represents A C) : False := by
  obtain ⟨S, hsub0, hlK⟩ := compress (chain_build C hm hr hs)
  have hsub : S ⊆ rawInputs.toFinset := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (hsub0 hx)
    exact List.mem_toFinset.mpr (of_decide_eq_true (List.all_eq_true.mp leaf_inputs y (List.mem_toFinset.mp hy)))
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
  have hlen : decide (9 < l.length) = false := by simp; omega
  have hcutf : (cuts l != allP) = false := by simp [hcut]
  rw [hlen, hcutf] at hrow
  simp only [Bool.false_or] at hrow
  have hdc := inDeadList_sound hrow
  exact dead_sound 8 (le_refl _) S (hlS ▸ hdc) hlK

end PEqualNP.Outside.V_meta_124390__k13_aux

theorem PEqualNP.Outside.V_meta_124390__k13 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 11832392101 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 11832392101 (6 * i.val + j.val)) C →
  13 ≤ C.size) := by
  refine ⟨?_, ?_⟩
  · exact ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 6] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [8, 11] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [14, 5] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [3, 10] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 16] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [4, 12] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [12, 9] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [13, 18] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [17, 20] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [13, 19] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [15, 22] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [21, 23] }], output := 24 } : PEqualNP.CircuitLowerBounds.Circuit), by simp [PEqualNP.MetaComplexity.Monotone2], by decide, by decide, by decide +kernel⟩
  · intro C hm _ hr
    by_contra hlt
    exact PEqualNP.Outside.V_meta_124390__k13_aux.no_small C hm (by omega) hr
