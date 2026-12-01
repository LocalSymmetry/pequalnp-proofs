import PEqualNP.Defs
import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_124099__k11_aux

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

private abbrev W := BitVec 598

private def ops (x y : W) : List W := [x &&& y, x ||| y]

private abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

private def sep (x : W) : BitVec 299 := ((x >>> 299) &&& ~~~x).setWidth 299

private def cuts (ws : List W) : BitVec 299 := ws.foldr (fun w v => sep w ||| v) 0

private def allP : BitVec 299 := BitVec.allOnes 299

private def goal : W := (BitVec.allOnes 299) ++ (0 : BitVec 299)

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

private def differs (i : Fin 299) (w : W) : Prop :=
  w.getLsbD (299 + i.val) = true ∧ w.getLsbD i.val = false

private theorem ops_differs (i : Fin 299) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  rcases hz with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases a.getLsbD (299 + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (299 + i.val) <;> cases b.getLsbD i.val <;> simp

private theorem goal_differs : ∀ i : Fin 299, differs i goal := by intro i; unfold differs; revert i; decide +kernel

private theorem cuts_spec (ws : List W) (i : Fin 299) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < 598 := by omega
    simp [sep, i.isLt, differs, hi, Nat.add_comm]

private theorem cuts_full {k : ℕ} {ws : List W} (h : live basicOps goal k ws.toFinset) :
    cuts ws = allP := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 299)[j]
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
  z == 0 || z == BitVec.allOnes 598 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

private def bit (k : Fin 598) (z : W) : Bool := z[k.val]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 598) :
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
    · exact ⟨BitVec.allOnes 598, by simp [possible],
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
  ∀ u ∈ w, u = 0 ∨ u = BitVec.allOnes 598 ∨ u ∈ available

private theorem classify {available : Finset W} {ws : List W} (hw : represents available ws)
    {z : W} (hz : possible ws z) :
    z = 0 ∨ z = BitVec.allOnes 598 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  have lift {t : W} (h : t = 0 ∨ t = BitVec.allOnes 598 ∨ t ∈ available) :
      t = 0 ∨ t = BitVec.allOnes 598 ∨ t ∈ available ∨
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
      · exact False.elim ((by decide +kernel : goal ≠ BitVec.allOnes 598) h)
      · exact h
  | cons g gs ih =>
    obtain ⟨z, hz, hstep⟩ := gate_table w w (fun _ h => h) g (hg g (by simp))
    have fn := ih (fun g' h => hg g' (by simp [h])) (w ++ [z])
    have he' : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, hstep] using he k
    have appendOK (h : z = 0 ∨ z = BitVec.allOnes 598 ∨ z ∈ av) :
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
  (.b (.b (.b (.b (.b (.b (.b (.l 0x2112284224508448a1089142112284224508448a1089142112284224508448a108914211228) (.l 0x3fffff800000fffffe000000000007fffff00000000000000000000000000000000000000004000508000a1000142000284000508000a1000142000284000508000a100014200028400050)) (.b (.l 0x1fffffc00000000000fffffe000003fffffffffff0000000000000000018c90631920c632418c648318c90631920c632418c648318c90631920c632418c648318c906) (.l 0x3fffffffffff000001fffffffffff800000fffffffffffffffffffffff000001fffffffffff9be91f37d23e6fa47cdf48f9be91f37d23e6fa47cdf48f9be91f37d23e6fa47cdf48f9be91f))) (.b (.b (.l 0x7ffffffffffffffffc00000000000000000000000000002113a8422750844ea1089d42113a8422750844ea1089d42113a8422750844ea1089d42113a8) (.l 0x3fffffffffff000000000003fffff800000000001fffffc00000000000000001fffffffffff83e00107c0020f80041f00083e00107c0020f80041f00083e00107c0020f80041f00083e001)) (.b (.l 0xffffffffffffffffffffffffffffffffffc0000000000000000000000000000211fa8423f50847ea108fd4211fa8423f50847ea108fd4211fa8423f50847ea108fd4211fa8) (.l 0x0)))) (.b (.b (.b (.l 0x7fffff000000000003fffff80001f00003e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000f80001f) (.l 0x3fffffffffff00000000000000000000000000000000000000000000000000000000000000021f22843e45087c8a10f91421f22843e45087c8a10f91421f22843e45087c8a10f91421f228)) (.b (.l 0x1fffffffffff800000fffffffffffffffffffffff000001fffffc000001ae90735d20e6ba41cd74839ae90735d20e6ba41cd74839ae90735d20e6ba41cd74839ae907) (.l 0x0))) (.b (.b (.l 0x3fffff800000000001fffffc000007fffff000001fffffc000000a690314d20629a40c534818a690314d20629a40c534818a690314d20629a40c534818a6903) (.l 0x3fffffffffff000001fffffc00000000000fffffe000003fffffffffff0000000000000000011e00423c0084780108f00211e00423c0084780108f00211e00423c0084780108f00211e004)) (.b (.l 0x7fffff000000000000000007ffffffffffffffffc000007ffffffffffe000003fffff840780080f00101e00203c0040780080f00101e00203c0040780080f00101e00203c0040780) (.l 0x0))))) (.b (.b (.b (.b (.l 0x3fffffa1123f42247e8448fd0891fa1123f42247e8448fd0891fa1123f42247e8448fd0891fa1123f) (.l 0x3fffff800000fffffe000000000007fffff000000000003ffffffffffffffffffffffc000004000708000e10001c2000384000708000e10001c2000384000708000e10001c200038400070)) (.b (.l 0x1fffffffffff800000fffffffffffffffff800000000001fffffc000007ea005fd400bfa8017f5002fea005fd400bfa8017f5002fea005fd400bfa8017f5002fea005) (.l 0x0))) (.b (.b (.l 0x3fffff800000000001fffffc00000000000000001fffffc000007e2001fc4003f88007f1000fe2001fc4003f88007f1000fe2001fc4003f88007f1000fe2001) (.l 0x3fffffffffff000000000003fffff800000000001fffffc000007fffff000001fffffffffff8be91f17d23e2fa47c5f48f8be91f17d23e2fa47c5f48f8be91f17d23e2fa47c5f48f8be91f)) (.b (.l 0x7fffff0000000000000000000000000000000000000000000000fffffe000003ffffffe0480fc0901f81203f02407e0480fc0901f81203f02407e0480fc0901f81203f02407e0480) (.l 0x0)))) (.b (.b (.b (.l 0x3ffffffffffffffffffffffc000002112684224d08449a1089342112684224d08449a1089342112684224d08449a108934211268) (.l 0x3fffffffffff00000000000000000000000000000000000000007fffff0000000000000000009e90213d20427a4084f48109e90213d20427a4084f48109e90213d20427a4084f48109e902)) (.b (.l 0xfffffffffffffffff8000000000000000000000000000000000000000000000211e28423c508478a108f14211e28423c508478a108f14211e28423c508478a108f14211e28) (.l 0x0))) (.b (.b (.l 0x1fffffc00000000000fffffe000003fffff800000000000000000000007e8004fd0009fa0013f40027e8004fd0009fa0013f40027e8004fd0009fa0013f40027e8004) (.l 0x3fffffffffff000001fffffffffff800000fffffffffffffffff800000000001fffffffffff93e00527c00a4f80149f00293e00527c00a4f80149f00293e00527c00a4f80149f00293e005)) (.b (.l 0x7ffffffffffffffffffffff800000000000000000000007ffffffffffe000003fffff8c5d8218bb0431760862ec10c5d8218bb0431760862ec10c5d8218bb0431760862ec10c5d82) (.l 0x0)))))) (.b (.b (.b (.b (.b (.l 0x3fffff800000000000000000000000000000000000000000000000000000000000000000000000000) (.l 0x3fffff800000fffffe000000000007fffff00000000000000000000000000000000003fffffc000508000a1000142000284000508000a1000142000284000508000a100014200028400050)) (.b (.l 0x1fffffc00000000000fffffe000003fffffffffff000000000003fffff98c91f31923e63247cc648f98c91f31923e63247cc648f98c91f31923e63247cc648f98c91f) (.l 0x0))) (.b (.b (.l 0x7ffffffffffffffffc000007fffff00000000000000000084b82109704212e08425c1084b82109704212e08425c1084b82109704212e08425c1084b82) (.l 0x3fffffffffff000000000003fffff800000000001fffffc000007fffff000001fffffc0000003e00107c0020f80041f00083e00107c0020f80041f00083e00107c0020f80041f00083e001)) (.b (.l 0xffffffffffffffffffffffffffffffffffc000007fffff00000000000000000085f8210bf04217e0842fc1085f8210bf04217e0842fc1085f8210bf04217e0842fc1085f82) (.l 0x0)))) (.b (.b (.b (.l 0x7fffff000000000003fffff88491f10923e21247c4248f88491f10923e21247c4248f88491f10923e21247c4248f88491f) (.l 0x3fffffffffff0000000000000000000000000000000000000000000000000000000003fffff81e01f03c03e07807c0f00f81e01f03c03e07807c0f00f81e01f03c03e07807c0f00f81e01f)) (.b (.l 0x1fffffffffff800000fffffffffffffffffffffff000001fffffffffff9ae91f35d23e6ba47cd748f9ae91f35d23e6ba47cd748f9ae91f35d23e6ba47cd748f9ae91f) (.l 0x0))) (.b (.b (.l 0x3fffff800000000001fffffc000007fffff000001fffffffffff8a691f14d23e29a47c5348f8a691f14d23e29a47c5348f8a691f14d23e29a47c5348f8a691f) (.l 0x3fffffffffff000001fffffc00000000000fffffe000003fffffffffff000000000003fffff99e91f33d23e67a47ccf48f99e91f33d23e67a47ccf48f99e91f33d23e67a47ccf48f99e91f)) (.b (.l 0x7ffffffffffffffffffffff80000000000000000000000000000fffffe000003fffff841c8008390010720020e40041c8008390010720020e40041c8008390010720020e40041c80) (.l 0x0))))) (.b (.b (.b (.b (.l 0x7fffff00000000000000000084902109204212408424810849021092042124084248108490210920421240842481084902) (.l 0x3fffff800000fffffe000000000007fffff000000000003ffffffffffffffffffffffffffffc0007f8000ff0001fe0003fc0007f8000ff0001fe0003fc0007f8000ff0001fe0003fc0007f)) (.b (.l 0x1fffffffffff800000fffffffffffffffff800000000001fffffffffff92a01f25403e4a807c9500f92a01f25403e4a807c9500f92a01f25403e4a807c9500f92a01f) (.l 0x0))) (.b (.b (.l 0x3fffff800000000001fffffc00000000000000001fffffffffff82201f04403e08807c1100f82201f04403e08807c1100f82201f04403e08807c1100f82201f) (.l 0x3fffffffffff000001fffffc00000000000fffffe000003fffff800000000000000003fffff91e00423c0084780108f00211e00423c0084780108f00211e00423c0084780108f00211e004)) (.b (.l 0x7fffff00000000000000000000000000000000000000007ffffffffffe000003fffff8c4d82189b04313608626c10c4d82189b04313608626c10c4d82189b04313608626c10c4d82) (.l 0x0)))) (.b (.b (.b (.l 0x3ffffffffffffffffffffffffffff80007f0000fe0001fc0003f80007f0000fe0001fc0003f80007f0000fe0001fc0003f80007f) (.l 0x3fffffffffff00000000000000000000000000000000000000007fffff000000000003fffff89e91f13d23e27a47c4f48f89e91f13d23e27a47c4f48f89e91f13d23e27a47c4f48f89e91f)) (.b (.l 0xfffffffffffffffff800000000000000000000007fffff00000000000000000085d0210ba0421740842e81085d0210ba0421740842e81085d0210ba0421740842e81085d02) (.l 0x0))) (.b (.b (.l 0x1fffffc00000000000fffffe000003fffff800000000000000003fffff90801f21003e42007c8400f90801f21003e42007c8400f90801f21003e42007c8400f90801f) (.l 0x3fffffffffff000001fffffffffff800000fffffffffffffffffffffff000001fffffc0000013e00527c00a4f80149f00293e00527c00a4f80149f00293e00527c00a4f80149f00293e005)) (.b (.l 0x7fffffffffffffffffffffffffffffffffffffffc000007ffffffffffe000003fffff841f80083f00107e0020fc0041f80083f00107e0020fc0041f80083f00107e0020fc0041f80) (.l 0x0))))))) (.b (.b (.b (.b (.b (.b (.l 0x7e0000fc0001f80003f00007e0000fc0001f80003f00007e0000fc0001f80003f00007e0000) (.l 0x3fffff800000fffffe000000000007fffff00000000000000000000000000000000000000007e0050fc00a1f80143f00287e0050fc00a1f80143f00287e0050fc00a1f80143f00287e0050)) (.b (.l 0x1fffffc00000000000fffffe000003fffffffffff000000000003fffff90801f21003e42007c8400f90801f21003e42007c8400f90801f21003e42007c8400f90801f) (.l 0x0))) (.b (.b (.l 0x7ffffffffffffffffc000007fffff00000000000000000000380000700000e00001c0000380000700000e00001c0000380000700000e00001c0000380) (.l 0x3fffffffffff000000000003fffff800000000001fffffc00000000000000001fffffffffff83e01f07c03e0f807c1f00f83e01f07c03e0f807c1f00f83e01f07c03e0f807c1f00f83e01f)) (.b (.l 0xffffffffffffffffffffffffffffffffffc000007fffff00000000000000000001f80003f00007e0000fc0001f80003f00007e0000fc0001f80003f00007e0000fc0001f80) (.l 0x0)))) (.b (.b (.b (.l 0x7fffff000000000003fffff884902109204212408424810849021092042124084248108490210920421240842481084902) (.l 0x3fffffffffff0000000000000000000000000000000000000000000000000000000003fffff81e00003c0000780000f00001e00003c0000780000f00001e00003c0000780000f00001e000)) (.b (.l 0x1fffffffffff800000fffffffffffffffffffffff000001fffffffffff92a01f25403e4a807c9500f92a01f25403e4a807c9500f92a01f25403e4a807c9500f92a01f) (.l 0x0))) (.b (.b (.l 0x3fffff800000000001fffffc000007fffff000001fffffffffff82201f04403e08807c1100f82201f04403e08807c1100f82201f04403e08807c1100f82201f) (.l 0x3fffffffffff000001fffffc00000000000fffffe000003fffffffffff0000000000000000019e90633d20c67a418cf48319e90633d20c67a418cf48319e90633d20c67a418cf48319e906)) (.b (.l 0x7fffff000000000000000007ffffffffffffffffc000007ffffffffffe000003fffff8c4f82189f04313e08627c10c4f82189f04313e08627c10c4f82189f04313e08627c10c4f82) (.l 0x0))))) (.b (.b (.b (.b (.l 0x7fffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (.l 0x3fffff800000fffffe000000000007fffff000000000003ffffffffffffffffffffffffffffc000708000e10001c2000384000708000e10001c2000384000708000e10001c200038400070)) (.b (.l 0x1fffffffffff800000fffffffffffffffff800000000001fffffffffff92a00525400a4a80149500292a00525400a4a80149500292a00525400a4a80149500292a005) (.l 0x0))) (.b (.b (.l 0x3fffff800000000001fffffc00000000000000001fffffffffff822001044002088004110008220010440020880041100082200104400208800411000822001) (.l 0x3fffffffffff000001fffffc00000000000fffffe000003fffff8000000000000000000000011e00423c0084780108f00211e00423c0084780108f00211e00423c0084780108f00211e004)) (.b (.l 0x7fffff00000000000000000000000000000000000000007ffffffffffe000003fffff840480080900101200202400404800809001012002024004048008090010120020240040480) (.l 0x0)))) (.b (.b (.b (.l 0x3ffffffffffffffffffffffffffff8000600000c0000180000300000600000c0000180000300000600000c000018000030000060) (.l 0x3fffffffffff00000000000000000000000000000000000000007fffff000000000003fffff89e90213d20427a4084f48109e90213d20427a4084f48109e90213d20427a4084f48109e902)) (.b (.l 0xfffffffffffffffff800000000000000000000007fffff00000000000000000001c0000380000700000e00001c0000380000700000e00001c0000380000700000e00001c00) (.l 0x0))) (.b (.b (.l 0x1fffffc00000000000fffffe000003fffff800000000000000003fffff908004210008420010840021080042100084200108400210800421000842001084002108004) (.l 0x3fffffffffff000001fffffffffff800000fffffffffffffffff800000000001fffffffffff93e01f27c03e4f807c9f00f93e01f27c03e4f807c9f00f93e01f27c03e4f807c9f00f93e01f)) (.b (.l 0x7fffffffffffffffffffffffffffffffffffffffc00000000000fffffe000003fffff841f80083f00107e0020fc0041f80083f00107e0020fc0041f80083f00107e0020fc0041f80) (.l 0x0)))))) (.b (.b (.b (.b (.b (.l 0x3fffff80001f00003e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000f80001f) (.l 0x3fffff800000fffffe000000000007fffff00000000000000000000000000000000003fffffc0005f8000bf00017e0002fc0005f8000bf00017e0002fc0005f8000bf00017e0002fc0005f)) (.b (.l 0x1fffffffffff800000fffffffffffffffff800000000001fffffc0000012a00525400a4a80149500292a00525400a4a80149500292a00525400a4a80149500292a005) (.l 0x0))) (.b (.b (.l 0x3fffff800000000001fffffc00000000000000001fffffc00000022001044002088004110008220010440020880041100082200104400208800411000822001) (.l 0x3fffffffffff000000000003fffff800000000001fffffc000007fffff000001fffffc000000be90317d2062fa40c5f4818be90317d2062fa40c5f4818be90317d2062fa40c5f4818be903)) (.b (.l 0x7fffff0000000000000000000000000000000000000000000000fffffe000003fffff840480080900101200202400404800809001012002024004048008090010120020240040480) (.l 0x0)))) (.b (.b (.b (.l 0x3ffffffffffffffffffffffc000000000600000c0000180000300000600000c0000180000300000600000c000018000030000060) (.l 0x3fffffffffff00000000000000000000000000000000000000007fffff0000000000000000001e00003c0000780000f00001e00003c0000780000f00001e00003c0000780000f00001e000)) (.b (.l 0xfffffffffffffffff8000000000000000000000000000000000000000000000001c0000380000700000e00001c0000380000700000e00001c0000380000700000e00001c00) (.l 0x0))) (.b (.b (.l 0x1fffffc00000000000fffffe000003fffff80000000000000000000000108004210008420010840021080042100084200108400210800421000842001084002108004) (.l 0x3fffffffffff000001fffffffffff800000fffffffffffffffff800000000001fffffc0000013e00527c00a4f80149f00293e00527c00a4f80149f00293e00527c00a4f80149f00293e005)) (.b (.l 0x7ffffffffffffffffffffff800000000000000000000007ffffffffffe000003fffff841c8008390010720020e40041c8008390010720020e40041c8008390010720020e40041c80) (.l 0x0))))) (.b (.b (.b (.b (.l 0x7fffff000000000000000007e4902fc9205f9240bf24817e4902fc9205f9240bf24817e4902fc9205f9240bf24817e4902) (.l 0x3fffffffffff00000000000000000000000000000000000000000000000000000000000000001e00003c0000780000f00001e00003c0000780000f00001e00003c0000780000f00001e000)) (.b (.l 0x1fffffffffff800000fffffffffffffffffffffff000001fffffc0000012a00525400a4a80149500292a00525400a4a80149500292a00525400a4a80149500292a005) (.l 0x0))) (.b (.b (.l 0x3fffff800000000001fffffc000007fffff000001fffffc00000022001044002088004110008220010440020880041100082200104400208800411000822001) (.l 0x3fffffffffff000001fffffc00000000000fffffe000003fffff800000000000000003fffff91e01f23c03e47807c8f00f91e01f23c03e47807c8f00f91e01f23c03e47807c8f00f91e01f)) (.b (.l 0x7fffff000000000000000007ffffffffffffffffc00000000000fffffe000003fffff840780080f00101e00203c0040780080f00101e00203c0040780080f00101e00203c0040780) (.l 0x0)))) (.b (.b (.b (.l 0x7ffffffffffffffffc0000000000000000000000000000000380000700000e00001c0000380000700000e00001c0000380000700000e00001c0000380) (.l 0x3fffffffffff000000000003fffff800000000001fffffc00000000000000001fffffc0000003e00107c0020f80041f00083e00107c0020f80041f00083e00107c0020f80041f00083e001)) (.b (.l 0xffffffffffffffffffffffffffffffffffc0000000000000000000000000000001f80003f00007e0000fc0001f80003f00007e0000fc0001f80003f00007e0000fc0001f80) (.l 0x0))) (.b (.b (.l 0x1fffffc00000000000fffffe000003fffffffffff00000000000000000108004210008420010840021080042100084200108400210800421000842001084002108004) (.l 0x3fffffffffff000001fffffffffff800000fffffffffffffffffffffff000001fffffc000001be90737d20e6fa41cdf4839be90737d20e6fa41cdf4839be90737d20e6fa41cdf4839be907)) (.b (.l 0x7fffffffffffffffffffffffffffffffffffffffc000007ffffffffffe000003fffff8c5f8218bf04317e0862fc10c5f8218bf04317e0862fc10c5f8218bf04317e0862fc10c5f82) (.l 0x0))))))))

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
  (.n 48 (.n 24 (.n 12 (.n 6 (.n 3 (.n 1 (.n 0 .e .e) (.n 2 .e .e)) (.n 5 (.n 4 .e .e) .e)) (.n 9 (.n 8 (.n 7 .e .e) .e) (.n 11 (.n 10 .e .e) .e))) (.n 18 (.n 15 (.n 14 (.n 13 .e .e) .e) (.n 17 (.n 16 .e .e) .e)) (.n 21 (.n 20 (.n 19 .e .e) .e) (.n 23 (.n 22 .e .e) .e)))) (.n 36 (.n 30 (.n 27 (.n 26 (.n 25 .e .e) .e) (.n 29 (.n 28 .e .e) .e)) (.n 33 (.n 32 (.n 31 .e .e) .e) (.n 35 (.n 34 .e .e) .e))) (.n 42 (.n 39 (.n 38 (.n 37 .e .e) .e) (.n 41 (.n 40 .e .e) .e)) (.n 45 (.n 44 (.n 43 .e .e) .e) (.n 47 (.n 46 .e .e) .e))))) (.n 73 (.n 61 (.n 55 (.n 52 (.n 50 (.n 49 .e .e) (.n 51 .e .e)) (.n 54 (.n 53 .e .e) .e)) (.n 58 (.n 57 (.n 56 .e .e) .e) (.n 60 (.n 59 .e .e) .e))) (.n 67 (.n 64 (.n 63 (.n 62 .e .e) .e) (.n 66 (.n 65 .e .e) .e)) (.n 70 (.n 69 (.n 68 .e .e) .e) (.n 72 (.n 71 .e .e) .e)))) (.n 85 (.n 79 (.n 76 (.n 75 (.n 74 .e .e) .e) (.n 78 (.n 77 .e .e) .e)) (.n 82 (.n 81 (.n 80 .e .e) .e) (.n 84 (.n 83 .e .e) .e))) (.n 91 (.n 88 (.n 87 (.n 86 .e .e) .e) (.n 90 (.n 89 .e .e) .e)) (.n 94 (.n 93 (.n 92 .e .e) .e) (.n 96 (.n 95 .e .e) .e))))))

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
  (.n 0xbb15f07 (.n 0xb919f07 (.n 0xb915f84 .e .e) .e) (.n 0xc17a2be (.n 0xbf15f04 .e .e) .e))
private def dead_4_c0 : BST :=
  (.n 0x5082fcf8c (.n 0x488ced213 (.n 0x488aed313 (.n 0x4888fd20c (.n 0x4882fd38c (.n 0x4882f950c .e .e) (.n 0x4888f940c .e .e)) (.n 0x488ae17a6 (.n 0x488ad19a6 .e .e) .e)) (.n 0x488afd204 (.n 0x488af9404 (.n 0x488af9307 .e .e) (.n 0x488af94a7 .e .e)) (.n 0x488ce17a4 (.n 0x488cd19a4 .e .e) .e))) (.n 0x4c88f920c (.n 0x4a8aed213 (.n 0x4a8ad19a4 (.n 0x488cf9207 .e .e) (.n 0x4a8ae17a4 .e .e)) (.n 0x4c82f938c (.n 0x4a8af9207 .e .e) .e)) (.n 0x4d9715f24 (.n 0x4d8ad1826 (.n 0x4c8af9204 .e .e) (.n 0x4d8cd1824 .e .e)) (.n 0x5082f910c (.n 0x4e8ad1824 .e .e) .e)))) (.n 0x568af8c97 (.n 0x5382f8f8c (.n 0x508afce04 (.n 0x508af9004 (.n 0x508af8f07 .e .e) (.n 0x508af909f .e .e)) (.n 0x518af8e07 (.n 0x508cf8e07 .e .e) .e)) (.n 0x5682fcb8c (.n 0x54a515f1c (.n 0x538af8e04 .e .e) (.n 0x5682f8d0c .e .e)) (.n 0x568af8c04 (.n 0x568af8b07 .e .e) .e))) (.n 0x5c82f8609 (.n 0x5982f8b8c (.n 0x568cf8a07 (.n 0x568afca04 .e .e) (.n 0x578af8a07 .e .e)) (.n 0x5ab115f14 (.n 0x598af8a04 .e .e) .e)) (.n 0x5c86f8607 (.n 0x5c82fc604 (.n 0x5c82f8707 .e .e) .e) (.n 0x5c8ad1904 (.n 0x5c8ad180a .e .e) .e)))))
private def dead_4_c1 : BST :=
  (.n 0x5c8cec807 (.n 0x5c8af8c84 (.n 0x5c8af0804 (.n 0x5c8ae5604 (.n 0x5c8ae1704 (.n 0x5c8ad9804 .e .e) (.n 0x5c8ae17a7 .e .e)) (.n 0x5c8aed393 (.n 0x5c8aec904 .e .e) .e)) (.n 0x5c8af8787 (.n 0x5c8af8383 (.n 0x5c8af8304 .e .e) (.n 0x5c8af8384 .e .e)) (.n 0x5c8af8b87 (.n 0x5c8af8984 .e .e) .e))) (.n 0x5c8af9b84 (.n 0x5c8af9484 (.n 0x5c8af9084 (.n 0x5c8af8f87 .e .e) (.n 0x5c8af9387 .e .e)) (.n 0x5c8af9984 (.n 0x5c8af9784 .e .e) .e)) (.n 0x5c8b11f07 (.n 0x5c8af9e84 (.n 0x5c8af9d04 .e .e) (.n 0x5c8b01f04 .e .e)) (.n 0x5c8ce1607 (.n 0x5c8cd1807 .e .e) .e)))) (.n 0x5ea905f0c (.n 0x5cb115f07 (.n 0x5c9b15f04 (.n 0x5c9715f07 (.n 0x5c8f15f07 .e .e) (.n 0x5c9b11f0c .e .e)) (.n 0x5ca915f04 (.n 0x5ca515f07 .e .e) .e)) (.n 0x5d8ae1607 (.n 0x5d82f8607 (.n 0x5cb515f04 .e .e) (.n 0x5d8ad1807 .e .e)) (.n 0x5e9b05f0c (.n 0x5d8aec807 .e .e) .e))) (.n 0x608ad1827 (.n 0x5f8ad1804 (.n 0x5eb915f07 (.n 0x5eb505f0c .e .e) (.n 0x5f82f8604 .e .e)) (.n 0x5f8aec804 (.n 0x5f8ae1604 .e .e) .e)) (.n 0x60bd15a30 (.n 0x60bd05f0c (.n 0x60b915f04 .e .e) .e) (.n 0x60bd15d90 (.n 0x60bd15c2c .e .e) .e)))))
private def dead_4 : BST :=
  (.n 0x5c8ad19a7 dead_4_c0 dead_4_c1)
private def dead_5_c0 : BST :=
  (.n 0x24417cf538c (.n 0x24417c88a0c (.n 0x244170bd30c (.n 0x244168cd30c (.n 0x244168c938c (.n 0x244168c150c (.n 0x5c8af8384 .e .e) .e) (.n 0x244168cd20e .e .e)) (.n 0x244170b938c (.n 0x244170b150c (.n 0x24416cc138c .e .e) .e) (.n 0x244170bd20e .e .e))) (.n 0x244176a880c (.n 0x2441769898c (.n 0x2441769098e (.n 0x244172b138c .e .e) .e) (.n 0x2441769c90c .e .e)) (.n 0x24417c7cc0c (.n 0x24417c70d0c (.n 0x2441789c80c .e .e) .e) (.n 0x24417c80b8c .e .e)))) (.n 0x24417c9cd8c (.n 0x24417c9c607 (.n 0x24417c98607 (.n 0x24417c90707 (.n 0x24417c90609 .e .e) .e) (.n 0x24417c9c606 .e .e)) (.n 0x24417c9c98c (.n 0x24417c9c60b (.n 0x24417c9c608 .e .e) .e) (.n 0x24417c9cc8c .e .e))) (.n 0x24417cad38c (.n 0x24417ca0604 (.n 0x24417c9d18c (.n 0x24417c9d08c .e .e) .e) (.n 0x24417ca538c .e .e)) (.n 0x24417cdd38c (.n 0x24417ccd38c (.n 0x24417cbd38c .e .e) .e) (.n 0x24417ce938c .e .e))))) (.n 0x24447c90606 (.n 0x244468c920c (.n 0x244368cd20c (.n 0x24417e90604 (.n 0x24417e7ca0c (.n 0x24417e70b8c .e .e) .e) (.n 0x244180f938c .e .e)) (.n 0x24437c90607 (.n 0x2443769098c (.n 0x244370bd20c .e .e) .e) (.n 0x244468c140c .e .e))) (.n 0x2444769090c (.n 0x244470b920c (.n 0x244470b140c (.n 0x24446cc120c .e .e) .e) (.n 0x244472b120c .e .e)) (.n 0x24447c70c0c (.n 0x2444789080c (.n 0x244476a080c .e .e) .e) (.n 0x24447c80a0c .e .e)))) (.n 0x24447ccd20c (.n 0x24447c90c8c (.n 0x24447c9060b (.n 0x24447c90608 (.n 0x24447c90607 .e .e) .e) (.n 0x24447c9098c .e .e)) (.n 0x24447ca520c (.n 0x24447c9c607 (.n 0x24447c9108c .e .e) .e) (.n 0x24447cbd20c .e .e))) (.n 0x244480f920c (.n 0x24447cf520c (.n 0x24447ce920c (.n 0x24447cdd20c .e .e) .e) (.n 0x24447e70a0c .e .e)) (.n 0x244568bd310 (.n 0x244568b1313 .e .e) (.n 0x244568c120a .e .e))))))
private def dead_5_c1 : BST :=
  (.n 0x244576e9204 (.n 0x244570bcf14 (.n 0x244568cd20f (.n 0x244568ccf14 (.n 0x244568c9204 (.n 0x244568c14a7 (.n 0x244568c1404 .e .e) .e) (.n 0x244568cce16 .e .e)) (.n 0x244568cd205 (.n 0x244568cd204 (.n 0x244568cd203 .e .e) .e) (.n 0x244568cd20b .e .e))) (.n 0x244570b1307 (.n 0x244568cd3a4 (.n 0x244568cd21f (.n 0x244568cd217 .e .e) .e) (.n 0x24456cc1204 .e .e)) (.n 0x244570b9204 (.n 0x244570b14a7 (.n 0x244570b1404 .e .e) .e) (.n 0x244570bce16 .e .e)))) (.n 0x24457690904 (.n 0x244570bd3a4 (.n 0x244570bd217 (.n 0x244570bd20f (.n 0x244570bd203 .e .e) .e) (.n 0x244570bd21f .e .e)) (.n 0x24457670b13 (.n 0x244572b1204 (.n 0x244570cd204 .e .e) .e) (.n 0x24457678a13 .e .e))) (.n 0x24457698807 (.n 0x24457690b93 (.n 0x2445769098f (.n 0x24457690983 .e .e) .e) (.n 0x24457690f93 .e .e)) (.n 0x244576a5390 (.n 0x244576a0804 (.n 0x2445769d213 .e .e) .e) (.n 0x244576cd204 .e .e))))) (.n 0x24457ca5204 (.n 0x24457c90383 (.n 0x24457c70c97 (.n 0x24457c70b07 (.n 0x24457ae1204 (.n 0x24457890804 .e .e) .e) (.n 0x24457c70c04 .e .e)) (.n 0x24457c84f94 (.n 0x24457c80a04 (.n 0x24457c78a07 .e .e) .e) (.n 0x24457c90304 .e .e))) (.n 0x24457c90c84 (.n 0x24457c90984 (.n 0x24457c90787 (.n 0x24457c90384 .e .e) .e) (.n 0x24457c90b87 .e .e)) (.n 0x24457c9c607 (.n 0x24457c91084 (.n 0x24457c90f87 .e .e) .e) (.n 0x24457c9d207 .e .e)))) (.n 0x244580f9204 (.n 0x24457cf5204 (.n 0x24457cdd204 (.n 0x24457ccd204 (.n 0x24457cbd204 .e .e) .e) (.n 0x24457ce9204 .e .e)) (.n 0x244580e1204 (.n 0x244580d1204 (.n 0x24457e70a04 .e .e) .e) (.n 0x244580ed204 .e .e))) (.n 0x244668b1213 (.n 0x244588ed213 (.n 0x244588e17a4 (.n 0x244588d19a4 .e .e) .e) (.n 0x244588f9207 .e .e)) (.n 0x244668c1207 (.n 0x244668bd210 .e .e) (.n 0x244668cce14 .e .e))))))
private def dead_5_c2 : BST :=
  (.n 0x26457c70a04 (.n 0x25457670a13 (.n 0x254168cd20c (.n 0x24477c90607 (.n 0x24467690807 (.n 0x24467670a13 (.n 0x244670bce14 .e .e) .e) (.n 0x24467c70a07 .e .e)) (.n 0x24478aed213 (.n 0x24478ae17a4 (.n 0x24478ad19a4 .e .e) .e) (.n 0x24478af9207 .e .e))) (.n 0x254568bd210 (.n 0x25417c90607 (.n 0x2541769098c (.n 0x254170bd20c .e .e) .e) (.n 0x254568b1213 .e .e)) (.n 0x254570b1207 (.n 0x254568cce14 (.n 0x254568c1207 .e .e) .e) (.n 0x254570bce14 .e .e)))) (.n 0x26417c70b8c (.n 0x25c88aed213 (.n 0x25c88ad19a4 (.n 0x25457c70a07 (.n 0x25457690807 .e .e) .e) (.n 0x25c88ae17a4 .e .e)) (.n 0x264170b138c (.n 0x264168c138c (.n 0x25c88af9207 .e .e) .e) (.n 0x2641769c80c .e .e))) (.n 0x2644769080c (.n 0x264468c120c (.n 0x26417c90604 (.n 0x26417c7ca0c .e .e) .e) (.n 0x264470b120c .e .e)) (.n 0x264570b1204 (.n 0x264568c1204 (.n 0x26447c70a0c .e .e) .e) (.n 0x26457690804 .e .e))))) (.n 0x26c57cd1204 (.n 0x26c568c1203 (.n 0x26c17cd138c (.n 0x26c168c138c (.n 0x26c168c130c (.n 0x26c168c120e .e .e) .e) (.n 0x26c176e138c .e .e)) (.n 0x26c568c0e16 (.n 0x26c568b1310 (.n 0x26c368c120c .e .e) .e) (.n 0x26c568c0f14 .e .e))) (.n 0x26c568c121f (.n 0x26c568c120f (.n 0x26c568c120b (.n 0x26c568c1205 .e .e) .e) (.n 0x26c568c1217 .e .e)) (.n 0x26c568cd204 (.n 0x26c568c13a4 (.n 0x26c568c138c .e .e) .e) (.n 0x26c576e1204 .e .e)))) (.n 0x26cb8ae1624 (.n 0x26c882f938c (.n 0x26c668c0e14 (.n 0x26c668b1210 (.n 0x26c588d1824 .e .e) .e) (.n 0x26c78ad1824 .e .e)) (.n 0x26cb82f920c (.n 0x26c88af9204 (.n 0x26c888f920c .e .e) .e) (.n 0x26cb8ad1824 .e .e))) (.n 0x274568c0e14 (.n 0x274168c120c (.n 0x26cb8af8e14 (.n 0x26cb8aed210 .e .e) .e) (.n 0x274568b1210 .e .e)) (.n 0x284168c110c (.n 0x27cd8ad1824 .e .e) (.n 0x284168c8f8c .e .e))))))
private def dead_5_c3 : BST :=
  (.n 0x284570bce17 (.n 0x28417cbcf8c (.n 0x28417c7c606 (.n 0x2841768880c (.n 0x284172b0f8c (.n 0x284170b8f8c (.n 0x284170b110c .e .e) .e) (.n 0x2841767c90c .e .e)) (.n 0x28417c70707 (.n 0x28417c70609 (.n 0x2841787c80c .e .e) .e) (.n 0x28417c78607 .e .e))) (.n 0x28417c7cc8c (.n 0x28417c7c60b (.n 0x28417c7c608 (.n 0x28417c7c607 .e .e) .e) (.n 0x28417c7c98c .e .e)) (.n 0x28417c8cf8c (.n 0x28417c84f8c (.n 0x28417c80604 .e .e) .e) (.n 0x28417c9c607 .e .e)))) (.n 0x284568c1004 (.n 0x28417e70604 (.n 0x28417ce8f8c (.n 0x28417cdcf8c (.n 0x28417cccf8c .e .e) .e) (.n 0x28417cf4f8c .e .e)) (.n 0x284568c0e0a (.n 0x28437c70607 (.n 0x284180f8f8c .e .e) .e) (.n 0x284568c0f07 .e .e))) (.n 0x28456cc0e04 (.n 0x284568cce17 (.n 0x284568c8e04 (.n 0x284568c109f .e .e) .e) (.n 0x284568cd204 .e .e)) (.n 0x284570b109f (.n 0x284570b1004 (.n 0x284570b0f07 .e .e) .e) (.n 0x284570b8e04 .e .e))))) (.n 0x28457c90384 (.n 0x28457c70304 (.n 0x28457678807 (.n 0x28457670904 (.n 0x284572b0e04 (.n 0x284570bd204 .e .e) .e) (.n 0x28457670b93 .e .e)) (.n 0x28457690984 (.n 0x28457684f90 (.n 0x28457680804 .e .e) .e) (.n 0x28457870804 .e .e))) (.n 0x28457c70b87 (.n 0x28457c70787 (.n 0x28457c70384 (.n 0x28457c70383 .e .e) .e) (.n 0x28457c70984 .e .e)) (.n 0x28457c7ce07 (.n 0x28457c7c607 (.n 0x28457c70c84 .e .e) .e) (.n 0x28457c84e04 .e .e)))) (.n 0x28467670807 (.n 0x28457cf4e04 (.n 0x28457cdce04 (.n 0x28457ccce04 (.n 0x28457cbce04 .e .e) .e) (.n 0x28457ce8e04 .e .e)) (.n 0x284668c0e07 (.n 0x284588f8e07 (.n 0x284580f8e04 .e .e) .e) (.n 0x284670b0e07 .e .e))) (.n 0x284d8af8e04 (.n 0x284d82f8f8c (.n 0x284b8af8e07 (.n 0x28478af8e07 .e .e) .e) (.n 0x284d88f8e0c .e .e)) (.n 0x28c568c0e07 (.n 0x28c17c70607 .e .e) (.n 0x28c570b0e07 .e .e))))))
private def dead_5_c4 : BST :=
  (.n 0x2b417c9c607 (.n 0x2b4168c8b8c (.n 0x2a4168c138c (.n 0x29c1767c80c (.n 0x29c168c0f8c (.n 0x29508af8e07 (.n 0x294d82f8e0c .e .e) .e) (.n 0x29c170b0f8c .e .e)) (.n 0x29c570b0e04 (.n 0x29c568c0e04 (.n 0x29c17c70604 .e .e) .e) (.n 0x29c57670804 .e .e))) (.n 0x2a5282f8e0c (.n 0x2a5082f8f8c (.n 0x2a4568c1204 (.n 0x2a4568c0e17 .e .e) .e) (.n 0x2a508af8e04 .e .e)) (.n 0x2a528aece10 (.n 0x2a528ae161c (.n 0x2a528ad181c .e .e) .e) (.n 0x2b4168c0d0c .e .e)))) (.n 0x2b417c58607 (.n 0x2b41765c90c (.n 0x2b4170b8b8c (.n 0x2b4170b0d0c (.n 0x2b416cc0b8c .e .e) .e) (.n 0x2b4172b0b8c .e .e)) (.n 0x2b417c50609 (.n 0x2b41785c80c (.n 0x2b41766880c .e .e) .e) (.n 0x2b417c50707 .e .e))) (.n 0x2b417c5c98c (.n 0x2b417c5c608 (.n 0x2b417c5c607 (.n 0x2b417c5c606 .e .e) .e) (.n 0x2b417c5c60b .e .e)) (.n 0x2b417c6cb8c (.n 0x2b417c64b8c (.n 0x2b417c60604 .e .e) .e) (.n 0x2b417c84b8c .e .e))))) (.n 0x2b4570b8a04 (.n 0x2b4568c0b07 (.n 0x2b417cf4b8c (.n 0x2b417cdcb8c (.n 0x2b417cccb8c (.n 0x2b417cbcb8c .e .e) .e) (.n 0x2b417ce8b8c .e .e)) (.n 0x2b437c50607 (.n 0x2b4180f8b8c (.n 0x2b417e50604 .e .e) .e) (.n 0x2b4568c0a0a .e .e))) (.n 0x2b4568cd204 (.n 0x2b4568c8a04 (.n 0x2b4568c0c97 (.n 0x2b4568c0c04 .e .e) .e) (.n 0x2b4568ccf94 .e .e)) (.n 0x2b4570b0c04 (.n 0x2b4570b0b07 (.n 0x2b456cc0a04 .e .e) .e) (.n 0x2b4570b0c97 .e .e)))) (.n 0x2b457850804 (.n 0x2b457658807 (.n 0x2b4572b0a04 (.n 0x2b4570bd204 (.n 0x2b4570bcf94 .e .e) .e) (.n 0x2b457650904 .e .e)) (.n 0x2b45767ca13 (.n 0x2b457664b90 (.n 0x2b457660804 .e .e) .e) (.n 0x2b457690984 .e .e))) (.n 0x2b457c50984 (.n 0x2b457c50384 (.n 0x2b457c50383 (.n 0x2b457c50304 .e .e) .e) (.n 0x2b457c50787 .e .e)) (.n 0x2b457c5ca07 (.n 0x2b457c5c607 .e .e) (.n 0x2b457c64a04 .e .e))))))
private def dead_5_c5 : BST :=
  (.n 0x2d5882f8a0c (.n 0x2b5282f8607 (.n 0x2b4668c0a07 (.n 0x2b457cdca04 (.n 0x2b457cbca04 (.n 0x2b457c90384 (.n 0x2b457c84a04 .e .e) .e) (.n 0x2b457ccca04 .e .e)) (.n 0x2b4580f8a04 (.n 0x2b457cf4a04 (.n 0x2b457ce8a04 .e .e) .e) (.n 0x2b4588f8a07 .e .e))) (.n 0x2b4d82f8b8c (.n 0x2b478af8a07 (.n 0x2b467650807 (.n 0x2b4670b0a07 .e .e) .e) (.n 0x2b4b8af8a07 .e .e)) (.n 0x2b5088f8607 (.n 0x2b4d8af8a04 (.n 0x2b4d88f8a0c .e .e) .e) (.n 0x2b508af8384 .e .e)))) (.n 0x2cc1765c80c (.n 0x2c4d82f8a0c (.n 0x2bc570b0a07 (.n 0x2bc568c0a07 (.n 0x2bc17c50607 .e .e) .e) (.n 0x2bc57650807 .e .e)) (.n 0x2cc168c0b8c (.n 0x2c568af8a07 (.n 0x2c5082f8607 .e .e) .e) (.n 0x2cc170b0b8c .e .e))) (.n 0x2d4168c138c (.n 0x2cc570b0a04 (.n 0x2cc568c0a04 (.n 0x2cc17c50604 .e .e) .e) (.n 0x2cc57650804 .e .e)) (.n 0x2d5682f8b8c (.n 0x2d4568c1204 (.n 0x2d4568c0f94 .e .e) .e) (.n 0x2d568af8a04 .e .e))))) (.n 0x2e417640707 (.n 0x2e4168c158c (.n 0x2e4168c060a (.n 0x2d588aeca10 (.n 0x2d588ae1614 (.n 0x2d588ad1814 .e .e) .e) (.n 0x2e4168c0609 .e .e)) (.n 0x2e4168c0d8c (.n 0x2e4168c0707 (.n 0x2e4168c060b .e .e) .e) (.n 0x2e4168c118c .e .e))) (.n 0x2e4170b0707 (.n 0x2e416cc0604 (.n 0x2e4168cd38c (.n 0x2e4168c8604 .e .e) .e) (.n 0x2e4170b0609 .e .e)) (.n 0x2e4172b0604 (.n 0x2e4170bd38c (.n 0x2e4170b8604 .e .e) .e) (.n 0x2e417640609 .e .e)))) (.n 0x2e417c3c607 (.n 0x2e417c30304 (.n 0x2e4176e060b (.n 0x2e41769c98c (.n 0x2e417648604 .e .e) .e) (.n 0x2e417840604 .e .e)) (.n 0x2e417c30404 (.n 0x2e417c30384 (.n 0x2e417c30383 .e .e) .e) (.n 0x2e417c30584 .e .e))) (.n 0x2e417c84604 (.n 0x2e417c64604 (.n 0x2e417c5c607 (.n 0x2e417c4c604 .e .e) .e) (.n 0x2e417c7c607 .e .e)) (.n 0x2e417ca4604 (.n 0x2e417c9c607 .e .e) (.n 0x2e417cbc604 .e .e))))))
private def dead_5_c6 : BST :=
  (.n 0x2e4570b0c84 (.n 0x2e4568c060b (.n 0x2e4568b080a (.n 0x2e4180f8604 (.n 0x2e417ce8604 (.n 0x2e417cdc604 (.n 0x2e417cd060b .e .e) .e) (.n 0x2e417cf4604 .e .e)) (.n 0x2e437640607 (.n 0x2e4370b0607 (.n 0x2e4368c0607 .e .e) .e) (.n 0x2e4482f8607 .e .e))) (.n 0x2e4568c0304 (.n 0x2e4568b8804 (.n 0x2e4568b1393 (.n 0x2e4568b0904 .e .e) .e) (.n 0x2e4568bd390 .e .e)) (.n 0x2e4568c0385 (.n 0x2e4568c0384 (.n 0x2e4568c0383 .e .e) .e) (.n 0x2e4568c0587 .e .e)))) (.n 0x2e4568cd204 (.n 0x2e4568c0f87 (.n 0x2e4568c0b87 (.n 0x2e4568c0984 (.n 0x2e4568c0787 .e .e) .e) (.n 0x2e4568c0c84 .e .e)) (.n 0x2e4568c1484 (.n 0x2e4568c1387 (.n 0x2e4568c1084 .e .e) .e) (.n 0x2e4568c1784 .e .e))) (.n 0x2e4570b0383 (.n 0x2e456ed1804 (.n 0x2e456cb0804 (.n 0x2e4568cd804 .e .e) .e) (.n 0x2e4570b0304 .e .e)) (.n 0x2e4570b0984 (.n 0x2e4570b0787 (.n 0x2e4570b0384 .e .e) .e) (.n 0x2e4570b0b87 .e .e))))) (.n 0x2e45769c807 (.n 0x2e457640304 (.n 0x2e4570bd204 (.n 0x2e4570b1387 (.n 0x2e4570b1084 (.n 0x2e4570b0f87 .e .e) .e) (.n 0x2e4570b1484 .e .e)) (.n 0x2e4570dd604 (.n 0x2e4570c0384 (.n 0x2e4570bd604 .e .e) .e) (.n 0x2e4574e1604 .e .e))) (.n 0x2e45765c807 (.n 0x2e457640787 (.n 0x2e457640384 (.n 0x2e457640383 .e .e) .e) (.n 0x2e45764c804 .e .e)) (.n 0x2e457684804 (.n 0x2e45767c807 (.n 0x2e457664804 .e .e) .e) (.n 0x2e457690984 .e .e)))) (.n 0x2e457c40384 (.n 0x2e4576e0384 (.n 0x2e4576c0384 (.n 0x2e4576bc804 (.n 0x2e4576a4804 .e .e) .e) (.n 0x2e4576dc804 .e .e)) (.n 0x2e457c1c202 (.n 0x2e457c1c201 (.n 0x2e457aec804 .e .e) .e) (.n 0x2e457c30384 .e .e))) (.n 0x2e457cc0384 (.n 0x2e457c90384 (.n 0x2e457c70384 (.n 0x2e457c50384 .e .e) .e) (.n 0x2e457cb0384 .e .e)) (.n 0x2e457ce0384 (.n 0x2e457cd0384 .e .e) (.n 0x2e457cec384 .e .e))))))
private def dead_5_c7 : BST :=
  (.n 0x2e5a8ae1604 (.n 0x2e4d8aec804 (.n 0x2e4b82f8607 (.n 0x2e478ad1807 (.n 0x2e4588ec807 (.n 0x2e4588e1607 (.n 0x2e4588d1807 .e .e) .e) (.n 0x2e4668b0807 .e .e)) (.n 0x2e4888f8607 (.n 0x2e478aec807 (.n 0x2e478ae1607 .e .e) .e) (.n 0x2e488af8384 .e .e))) (.n 0x2e4d88d180c (.n 0x2e4b8aec807 (.n 0x2e4b8ae1607 (.n 0x2e4b8ad1807 .e .e) .e) (.n 0x2e4d82f8604 .e .e)) (.n 0x2e4d8ad1804 (.n 0x2e4d88ec80c (.n 0x2e4d88e160c .e .e) .e) (.n 0x2e4d8ae1604 .e .e)))) (.n 0x2e548aec804 (.n 0x2e528ae1607 (.n 0x2e5282f8607 (.n 0x2e508af8384 (.n 0x2e4f82d180c .e .e) .e) (.n 0x2e528ad1807 .e .e)) (.n 0x2e548ad1804 (.n 0x2e5482f8604 (.n 0x2e528aec807 .e .e) .e) (.n 0x2e548ae1604 .e .e))) (.n 0x2e588ae1607 (.n 0x2e5882f8607 (.n 0x2e568af8384 (.n 0x2e5582d180c .e .e) .e) (.n 0x2e588ad1807 .e .e)) (.n 0x2e5a82f8604 (.n 0x2e588aec807 .e .e) (.n 0x2e5a8ad1804 .e .e))))) (.n 0x2f5c8ad1807 (.n 0x2f4d82ec80c (.n 0x2ec17640607 (.n 0x2ec168c0607 (.n 0x2e5b82d180c (.n 0x2e5a8aec804 .e .e) .e) (.n 0x2ec170b0607 .e .e)) (.n 0x2f4d82d180c (.n 0x2f4882f8607 (.n 0x2ec568b0807 .e .e) .e) (.n 0x2f4d82e160c .e .e))) (.n 0x2f5682f8607 (.n 0x2f5482e160c (.n 0x2f5482d180c (.n 0x2f5082f8607 .e .e) .e) (.n 0x2f5482ec80c .e .e)) (.n 0x2f5a82ec80c (.n 0x2f5a82e160c (.n 0x2f5a82d180c .e .e) .e) (.n 0x2f5c82f8607 .e .e)))) (.n 0x305c82f8604 (.n 0x2fc17640604 (.n 0x2fc168c0604 (.n 0x2f5c8aec807 (.n 0x2f5c8ae1607 .e .e) .e) (.n 0x2fc170b0604 .e .e)) (.n 0x304568b1390 (.n 0x304168c138c (.n 0x2fc568b0804 .e .e) .e) (.n 0x304568c1204 .e .e))) (.n 0x305e82e160c (.n 0x305c8aec804 (.n 0x305c8ae1604 (.n 0x305c8ad1804 .e .e) .e) (.n 0x305e82d180c .e .e)) (.n 0x305e8ad1610 (.n 0x305e82ec80c .e .e) (.n 0x30dc82d180c .e .e))))))
private def dead_5 : BST :=
  (.n 0x28c57670807 (.n 0x244670b1207 (.n 0x244568c1307 dead_5_c0 dead_5_c1) (.n 0x28416cc0f8c dead_5_c2 dead_5_c3)) (.n 0x2e417ccc604 (.n 0x2b457c7ca07 dead_5_c4 dead_5_c5) (.n 0x2e4582f8384 dead_5_c6 dead_5_c7)))
private def dead_6_c0 : BST :=
  (.n 0x1220b45c9c80c (.n 0x2b417c5c607 (.n 0x24457c90384 (.n 0x244568cd204 (.n 0x24447c90607 (.n 0x24417c9c607 .e .e) .e) (.n 0x24457690984 (.n 0x244570bd204 .e .e) .e)) (.n 0x28417c7c607 (.n 0x26c568c1204 (.n 0x26c168c138c .e .e) .e) (.n 0x28457c70384 .e .e))) (.n 0x2e457640384 (.n 0x2e417c30384 (.n 0x2e4168c060b (.n 0x2b457c50384 .e .e) .e) (.n 0x2e4570b0384 (.n 0x2e4568c0384 .e .e) .e)) (.n 0x1220b4589c90c (.n 0x1220b4589898c (.n 0x1220b4589098e .e .e) .e) (.n 0x1220b458a880c .e .e)))) (.n 0x1220b4609118c (.n 0x1220b46088a0c (.n 0x1220b46070d0c (.n 0x1220b45e9880c (.n 0x1220b45e9080e .e .e) .e) (.n 0x1220b46080b8c (.n 0x1220b4607cc0c .e .e) .e)) (.n 0x1220b46090707 (.n 0x1220b4609060a (.n 0x1220b46090609 .e .e) .e) (.n 0x1220b46090d8c .e .e))) (.n 0x1220b4609c60b (.n 0x1220b4609c606 (.n 0x1220b46098607 (.n 0x1220b4609460b .e .e) .e) (.n 0x1220b4609c608 (.n 0x1220b4609c607 .e .e) .e)) (.n 0x1220b4609cd8c (.n 0x1220b4609cc8c (.n 0x1220b4609c98c .e .e) .e) (.n 0x1220b4609d08c .e .e)))))
private def dead_6_c1 : BST :=
  (.n 0x1220b56690604 (.n 0x1220b46670b0c (.n 0x1220b4629060b (.n 0x1220b460ad20c (.n 0x1220b460a538c (.n 0x1220b460a0604 .e .e) .e) (.n 0x1220b460bd38c (.n 0x1220b460ad38c .e .e) .e)) (.n 0x1220b46490604 (.n 0x1220b4647ca0c (.n 0x1220b46470b8c .e .e) .e) (.n 0x1220b46670a0e .e .e))) (.n 0x1220b4669078c (.n 0x1220b46690604 (.n 0x1220b46690603 (.n 0x1220b46678a0c .e .e) .e) (.n 0x1220b4669060b (.n 0x1220b46690605 .e .e) .e)) (.n 0x1220b4669d20c (.n 0x1220b46690f8c (.n 0x1220b46690b8c .e .e) .e) (.n 0x1220b466c138c .e .e)))) (.n 0x1220b85890707 (.n 0x1220b85870d0c (.n 0x1220b6607ca0c (.n 0x1220b66070b8c (.n 0x1220b6589c80c .e .e) .e) (.n 0x1220b768c138c (.n 0x1220b66090604 .e .e) .e)) (.n 0x1220b85888a0c (.n 0x1220b85880b8c (.n 0x1220b8587cc0c .e .e) .e) (.n 0x1220b85890609 .e .e))) (.n 0x1220b8589c60b (.n 0x1220b8589c607 (.n 0x1220b8589c606 (.n 0x1220b85898607 .e .e) .e) (.n 0x1220b8589c608 .e .e)) (.n 0x1220b8589cd8c (.n 0x1220b8589cc8c (.n 0x1220b8589c98c .e .e) .e) (.n 0x1220b8589d08c .e .e)))))
private def dead_6_c2 : BST :=
  (.n 0x1220ba70b138c (.n 0x1220b85e9078c (.n 0x1220b85c90604 (.n 0x1220b858ad38c (.n 0x1220b858a538c (.n 0x1220b858a0604 .e .e) .e) (.n 0x1220b85c7ca0c (.n 0x1220b85c70b8c .e .e) .e)) (.n 0x1220b85e78a0c (.n 0x1220b85e70b0c (.n 0x1220b85e70a0e .e .e) .e) (.n 0x1220b85e90603 .e .e))) (.n 0x1220b86690604 (.n 0x1220b85e9d20c (.n 0x1220b85e90f8c (.n 0x1220b85e90b8c .e .e) .e) (.n 0x1220b8609c607 (.n 0x1220b85eb138c .e .e) .e)) (.n 0x1220b9587ca0c (.n 0x1220b95870b8c (.n 0x1220b86eb138c .e .e) .e) (.n 0x1220b95890604 .e .e)))) (.n 0x1220bb4840707 (.n 0x1220bb3e5090c (.n 0x1220bb385c90c (.n 0x1220bb385898c (.n 0x1220bb385098e .e .e) .e) (.n 0x1220bb3c5098c (.n 0x1220bb386880c .e .e) .e)) (.n 0x1220bb445080c (.n 0x1220bb405c80c (.n 0x1220bb3e6080c .e .e) .e) (.n 0x1220bb4840609 .e .e))) (.n 0x1220bb487c98c (.n 0x1220bb484c78c (.n 0x1220bb484c603 (.n 0x1220bb4848604 .e .e) .e) (.n 0x1220bb485c98c .e .e)) (.n 0x1220bb4e40607 (.n 0x1220bb4e40606 (.n 0x1220bb4c40607 .e .e) .e) (.n 0x1220bb4e40608 .e .e)))))
private def dead_6_c3 : BST :=
  (.n 0x1220be3850609 (.n 0x1220bb609c607 (.n 0x1220bb4e9098c (.n 0x1220bb4e6c80c (.n 0x1220bb4e6480c (.n 0x1220bb4e4c80c .e .e) .e) (.n 0x1220bb4e8c80c (.n 0x1220bb4e8480c .e .e) .e)) (.n 0x1220bb569c80c (.n 0x1220bb529c80c (.n 0x1220bb5040604 .e .e) .e) (.n 0x1220bb5e9c80c .e .e))) (.n 0x1220bc385c80c (.n 0x1220bb709060b (.n 0x1220bb6e9c80c (.n 0x1220bb6690604 .e .e) .e) (.n 0x1220bb7490604 (.n 0x1220bb709c607 .e .e) .e)) (.n 0x1220bd7090604 (.n 0x1220bc4840604 (.n 0x1220bc3e5080c .e .e) .e) (.n 0x1220bd769c80c .e .e)))) (.n 0x1220be3c50607 (.n 0x1220be385c60b (.n 0x1220be385c606 (.n 0x1220be3858607 (.n 0x1220be3850707 .e .e) .e) (.n 0x1220be385c608 (.n 0x1220be385c607 .e .e) .e)) (.n 0x1220be3864b8c (.n 0x1220be3860604 (.n 0x1220be385c98c .e .e) .e) (.n 0x1220be386cb8c .e .e))) (.n 0x1220be3e5098c (.n 0x1220be3e50608 (.n 0x1220be3e50607 (.n 0x1220be3e50606 .e .e) .e) (.n 0x1220be3e5060b .e .e)) (.n 0x1220be4050604 (.n 0x1220be3e64a0c (.n 0x1220be3e5c607 .e .e) .e) (.n 0x1220be4270b8c .e .e)))))
private def dead_6_c4 : BST :=
  (.n 0x1220be5290604 (.n 0x1220be487c607 (.n 0x1220be4830584 (.n 0x1220be4830383 (.n 0x1220be4830304 (.n 0x1220be467ca0c .e .e) .e) (.n 0x1220be4830404 (.n 0x1220be4830384 .e .e) .e)) (.n 0x1220be485c607 (.n 0x1220be484c604 (.n 0x1220be483c607 .e .e) .e) (.n 0x1220be4864604 .e .e))) (.n 0x1220be4e50607 (.n 0x1220be4e30382 (.n 0x1220be4e30381 (.n 0x1220be4884604 .e .e) .e) (.n 0x1220be4e40607 (.n 0x1220be4e30384 .e .e) .e)) (.n 0x1220be4e7c607 (.n 0x1220be4e70607 (.n 0x1220be4e5c607 .e .e) .e) (.n 0x1220be4e90607 .e .e)))) (.n 0x1220be6e70b8c (.n 0x1220be6670b8c (.n 0x1220be5e7ca0c (.n 0x1220be5e70b8c (.n 0x1220be589c607 .e .e) .e) (.n 0x1220be609c607 (.n 0x1220be5e90604 .e .e) .e)) (.n 0x1220be689060b (.n 0x1220be6690604 (.n 0x1220be667ca0c .e .e) .e) (.n 0x1220be689c607 .e .e))) (.n 0x1220be747ca0c (.n 0x1220be709c607 (.n 0x1220be6e90604 (.n 0x1220be6e7ca0c .e .e) .e) (.n 0x1220be7470b8c .e .e)) (.n 0x1220be7a70b8c (.n 0x1220be769c607 (.n 0x1220be7490604 .e .e) .e) (.n 0x1220be7a7ca0c .e .e)))))
private def dead_6_c5 : BST :=
  (.n 0x1222346070c0c (.n 0x1221b45e9080c (.n 0x1220c07c7ca0c (.n 0x1220c07090604 (.n 0x1220c06890604 (.n 0x1220bf3850604 .e .e) .e) (.n 0x1220c07c70b8c (.n 0x1220c07690604 .e .e) .e)) (.n 0x122134609c607 (.n 0x122134609060b (.n 0x1220c07c90604 .e .e) .e) (.n 0x1221b4589098c .e .e))) (.n 0x1221bb4840607 (.n 0x1221b85890607 (.n 0x1221b46670a0c (.n 0x1221b46090607 .e .e) .e) (.n 0x1221bb385098c (.n 0x1221b85e70a0c .e .e) .e)) (.n 0x12223458a080c (.n 0x122234589090c (.n 0x1221be3850607 .e .e) .e) (.n 0x1222345c9080c .e .e)))) (.n 0x12223460a520c (.n 0x122234609098c (.n 0x1222346090608 (.n 0x1222346090606 (.n 0x1222346080a0c .e .e) .e) (.n 0x1222346090687 (.n 0x122234609060b .e .e) .e)) (.n 0x1222346094607 (.n 0x122234609108c (.n 0x1222346090c8c .e .e) .e) (.n 0x122234609c607 .e .e))) (.n 0x1222366070a0c (.n 0x12223466c120c (.n 0x1222346470a0c (.n 0x12223460bd20c .e .e) .e) (.n 0x122236589080c .e .e)) (.n 0x1222385880a0c (.n 0x1222385870c0c (.n 0x12223768c120c .e .e) .e) (.n 0x1222385890606 .e .e)))))
private def dead_6_c6 : BST :=
  (.n 0x12223b4e40607 (.n 0x1222395870a0c (.n 0x12223858a520c (.n 0x1222385890c8c (.n 0x122238589098c (.n 0x122238589060b .e .e) .e) (.n 0x122238589c607 (.n 0x122238589108c .e .e) .e)) (.n 0x1222386090607 (.n 0x1222385eb120c (.n 0x1222385c70a0c .e .e) .e) (.n 0x1222386eb120c .e .e))) (.n 0x12223b4840608 (.n 0x12223b386080c (.n 0x12223b385090c (.n 0x12223a70b120c .e .e) .e) (.n 0x12223b4840606 (.n 0x12223b405080c .e .e) .e)) (.n 0x12223b486480c (.n 0x12223b484c80c (.n 0x12223b484060b .e .e) .e) (.n 0x12223b488480c .e .e)))) (.n 0x12223e385060b (.n 0x12223c385080c (.n 0x12223b6090607 (.n 0x12223b5e9080c (.n 0x12223b529080c .e .e) .e) (.n 0x12223b7090607 (.n 0x12223b6e9080c .e .e) .e)) (.n 0x12223e3850607 (.n 0x12223e3850606 (.n 0x12223d769080c .e .e) .e) (.n 0x12223e3850608 .e .e))) (.n 0x12223e4270a0c (.n 0x12223e3864a0c (.n 0x12223e385c607 (.n 0x12223e385098c .e .e) .e) (.n 0x12223e3e50607 .e .e)) (.n 0x12223e4830384 (.n 0x12223e4830382 (.n 0x12223e4830381 .e .e) .e) (.n 0x12223e4840607 .e .e)))))
private def dead_6_c7 : BST :=
  (.n 0x1222b45890985 (.n 0x12223e7a70a0c (.n 0x12223e6890607 (.n 0x12223e5e70a0c (.n 0x12223e5890607 (.n 0x12223e4870607 .e .e) .e) (.n 0x12223e6670a0c (.n 0x12223e6090607 .e .e) .e)) (.n 0x12223e7470a0c (.n 0x12223e7090607 (.n 0x12223e6e70a0c .e .e) .e) (.n 0x12223e7690607 .e .e))) (.n 0x1222b45870b13 (.n 0x12224170bd20c (.n 0x12224168cd20c (.n 0x1222407c70a0c .e .e) .e) (.n 0x1222417c90607 (.n 0x122241769098c .e .e) .e)) (.n 0x1222b45890904 (.n 0x1222b4589080a (.n 0x1222b45878a13 .e .e) .e) (.n 0x1222b45890983 .e .e)))) (.n 0x1222b45e78a10 (.n 0x1222b4589d213 (.n 0x1222b45890b93 (.n 0x1222b4589098f (.n 0x1222b4589098b .e .e) .e) (.n 0x1222b45898807 (.n 0x1222b45890f93 .e .e) .e)) (.n 0x1222b45c90804 (.n 0x1222b458a5390 (.n 0x1222b458a0804 .e .e) .e) (.n 0x1222b45e70b10 .e .e))) (.n 0x1222b45e90984 (.n 0x1222b45e9080b (.n 0x1222b45e90805 (.n 0x1222b45e90803 .e .e) .e) (.n 0x1222b45e9080f .e .e)) (.n 0x1222b45e9d210 (.n 0x1222b45e90f90 (.n 0x1222b45e90b90 .e .e) .e) (.n 0x1222b46070a0a .e .e)))))
private def dead_6_c8 : BST :=
  (.n 0x1222b46670a03 (.n 0x1222b46090787 (.n 0x1222b46090304 (.n 0x1222b46078a07 (.n 0x1222b46070c97 (.n 0x1222b46070c04 .e .e) .e) (.n 0x1222b46084f94 (.n 0x1222b46080a04 .e .e) .e)) (.n 0x1222b46090587 (.n 0x1222b46090385 (.n 0x1222b46090383 .e .e) .e) (.n 0x1222b4609060b .e .e))) (.n 0x1222b4609c607 (.n 0x1222b46090c84 (.n 0x1222b46090b87 (.n 0x1222b46090984 .e .e) .e) (.n 0x1222b46091084 (.n 0x1222b46090f87 .e .e) .e)) (.n 0x1222b460bd204 (.n 0x1222b460a5204 (.n 0x1222b4609d207 .e .e) .e) (.n 0x1222b46470a04 .e .e)))) (.n 0x1222b46690804 (.n 0x1222b4667ce14 (.n 0x1222b46670a0b (.n 0x1222b46670a05 (.n 0x1222b46670a04 .e .e) .e) (.n 0x1222b46670b94 (.n 0x1222b46670a0f .e .e) .e)) (.n 0x1222b46690384 (.n 0x1222b46690202 (.n 0x1222b46690201 .e .e) .e) (.n 0x1222b46690604 .e .e))) (.n 0x1222b466c1204 (.n 0x1222b46690e04 (.n 0x1222b46690a04 (.n 0x1222b46690984 .e .e) .e) (.n 0x1222b466bd204 (.n 0x1222b466b1204 .e .e) .e)) (.n 0x1222b768c1204 (.n 0x1222b66070a04 (.n 0x1222b65890804 .e .e) .e) (.n 0x1222b85870b07 .e .e)))))
private def dead_6_c9 : BST :=
  (.n 0x1222b85e90202 (.n 0x1222b85890f87 (.n 0x1222b85890383 (.n 0x1222b85880a04 (.n 0x1222b85878a07 (.n 0x1222b85870c97 .e .e) .e) (.n 0x1222b85890304 (.n 0x1222b85884f94 .e .e) .e)) (.n 0x1222b85890b87 (.n 0x1222b85890984 (.n 0x1222b85890787 .e .e) .e) (.n 0x1222b85890c84 .e .e))) (.n 0x1222b85e70a03 (.n 0x1222b8589d207 (.n 0x1222b8589c607 (.n 0x1222b85891084 .e .e) .e) (.n 0x1222b85c70a04 (.n 0x1222b858a5204 .e .e) .e)) (.n 0x1222b85e7ce14 (.n 0x1222b85e70b94 (.n 0x1222b85e70a0f .e .e) .e) (.n 0x1222b85e90201 .e .e)))) (.n 0x1222b95870a04 (.n 0x1222b85eb1204 (.n 0x1222b85e90804 (.n 0x1222b85e90604 (.n 0x1222b85e90384 .e .e) .e) (.n 0x1222b85e90e04 (.n 0x1222b85e90a04 .e .e) .e)) (.n 0x1222b868bd204 (.n 0x1222b86670a04 (.n 0x1222b86090384 .e .e) .e) (.n 0x1222b86eb1204 .e .e))) (.n 0x1222bb385098f (.n 0x1222bb3850904 (.n 0x1222ba70b1204 (.n 0x1222ba68b1204 .e .e) .e) (.n 0x1222bb3850983 .e .e)) (.n 0x1222bb3860804 (.n 0x1222bb385ca13 (.n 0x1222bb3858807 .e .e) .e) (.n 0x1222bb3864b90 .e .e)))))
private def dead_6_c10 : BST :=
  (.n 0x1222bb5e90804 (.n 0x1222bb484c804 (.n 0x1222bb4840787 (.n 0x1222bb427ca10 (.n 0x1222bb4050804 (.n 0x1222bb3e70a13 .e .e) .e) (.n 0x1222bb4840383 (.n 0x1222bb4840304 .e .e) .e)) (.n 0x1222bb484c384 (.n 0x1222bb484c202 (.n 0x1222bb484c201 .e .e) .e) (.n 0x1222bb484c604 .e .e))) (.n 0x1222bb4884804 (.n 0x1222bb4864804 (.n 0x1222bb485c807 (.n 0x1222bb4850984 .e .e) .e) (.n 0x1222bb487c807 (.n 0x1222bb4870984 .e .e) .e)) (.n 0x1222bb5290804 (.n 0x1222bb4e90807 (.n 0x1222bb4e40607 .e .e) .e) (.n 0x1222bb5890984 .e .e)))) (.n 0x1222be3850304 (.n 0x1222bb7470a04 (.n 0x1222bb6890984 (.n 0x1222bb6670a04 (.n 0x1222bb6090384 .e .e) .e) (.n 0x1222bb7090384 (.n 0x1222bb6e90804 .e .e) .e)) (.n 0x1222bd7070a04 (.n 0x1222bd6890804 (.n 0x1222bc3850804 .e .e) .e) (.n 0x1222bd7690804 .e .e))) (.n 0x1222be385c607 (.n 0x1222be3850787 (.n 0x1222be3850384 (.n 0x1222be3850383 .e .e) .e) (.n 0x1222be3850984 .e .e)) (.n 0x1222be3e50607 (.n 0x1222be3864a04 (.n 0x1222be385ca07 .e .e) .e) (.n 0x1222be3e70a07 .e .e)))))
private def dead_6_c11 : BST :=
  (.n 0x1222c170bd204 (.n 0x1222be6890384 (.n 0x1222be4870384 (.n 0x1222be4830384 (.n 0x1222be481c202 (.n 0x1222be481c201 .e .e) .e) (.n 0x1222be4850384 (.n 0x1222be4840384 .e .e) .e)) (.n 0x1222be6090384 (.n 0x1222be5e70a04 (.n 0x1222be5890384 .e .e) .e) (.n 0x1222be6670a04 .e .e))) (.n 0x1222c06870a04 (.n 0x1222be7470a04 (.n 0x1222be7090384 (.n 0x1222be6e70a04 .e .e) .e) (.n 0x1222be7a70a04 (.n 0x1222be7690384 .e .e) .e)) (.n 0x1222c07c70a04 (.n 0x1222c07670a04 (.n 0x1222c07070a04 .e .e) .e) (.n 0x1222c168cd204 .e .e)))) (.n 0x1222c47c70a07 (.n 0x1222c468cce14 (.n 0x1222c468b1213 (.n 0x1222c17c90384 (.n 0x1222c17690984 .e .e) .e) (.n 0x1222c468c1207 (.n 0x1222c468bd210 .e .e) .e)) (.n 0x1222c47670a13 (.n 0x1222c470bce14 (.n 0x1222c470b1207 .e .e) .e) (.n 0x1222c47690807 .e .e))) (.n 0x1223385870a07 (.n 0x1223345e70a10 (.n 0x1223345890807 (.n 0x1223345870a13 .e .e) .e) (.n 0x1223346070a07 .e .e)) (.n 0x1223b85890607 (.n 0x1223b46090607 (.n 0x12233b3850807 .e .e) .e) (.n 0x1223bb4840607 .e .e)))))
private def dead_6_c12 : BST :=
  (.n 0x12a2b45870a13 (.n 0x1260b4609c607 (.n 0x1223c570bce14 (.n 0x1223c568c1207 (.n 0x1223c568bd210 (.n 0x1223c568b1213 .e .e) .e) (.n 0x1223c570b1207 (.n 0x1223c568cce14 .e .e) .e)) (.n 0x1223c57c70a07 (.n 0x1223c57690807 (.n 0x1223c57670a13 .e .e) .e) (.n 0x1260b4609060b .e .e))) (.n 0x12a0b85890607 (.n 0x12a0b45e9080c (.n 0x12a0b4589098c (.n 0x1260b46690604 .e .e) .e) (.n 0x12a0b46670a0c (.n 0x12a0b46090607 .e .e) .e)) (.n 0x12a0bb4840607 (.n 0x12a0bb385098c (.n 0x12a0b85e70a0c .e .e) .e) (.n 0x12a0be3850607 .e .e)))) (.n 0x12e44568bd210 (.n 0x12e44168cd20c (.n 0x12a2b46070a07 (.n 0x12a2b45e70a10 (.n 0x12a2b45890807 .e .e) .e) (.n 0x12a2bb3850807 (.n 0x12a2b85870a07 .e .e) .e)) (.n 0x12e4417c90607 (.n 0x12e441769098c (.n 0x12e44170bd20c .e .e) .e) (.n 0x12e44568b1213 .e .e))) (.n 0x12e4457670a13 (.n 0x12e44570b1207 (.n 0x12e44568cce14 (.n 0x12e44568c1207 .e .e) .e) (.n 0x12e44570bce14 .e .e)) (.n 0x1320b4589c80c (.n 0x12e4457c70a07 (.n 0x12e4457690807 .e .e) .e) (.n 0x1320b46070b8c .e .e)))))
private def dead_6_c13 : BST :=
  (.n 0x1360b46074b8c (.n 0x1322385870a0c (.n 0x1320bb3e5080c (.n 0x1320b8587ca0c (.n 0x1320b85870b8c (.n 0x1320b46090604 .e .e) .e) (.n 0x1320bb385c80c (.n 0x1320b85890604 .e .e) .e)) (.n 0x132234589080c (.n 0x1320be3850604 (.n 0x1320bb4840604 .e .e) .e) (.n 0x1322346070a0c .e .e))) (.n 0x1360b4589080e (.n 0x1322b46070a04 (.n 0x1322b45890804 (.n 0x13223b385080c .e .e) .e) (.n 0x1322bb3850804 (.n 0x1322b85870a04 .e .e) .e)) (.n 0x1360b46070a0e (.n 0x1360b4589c80c (.n 0x1360b4589880c .e .e) .e) (.n 0x1360b46070b0c .e .e)))) (.n 0x1360b4609c601 (.n 0x1360b4609060b (.n 0x1360b4607cb8c (.n 0x1360b4607ca8c (.n 0x1360b46078a0c .e .e) .e) (.n 0x1360b46090605 (.n 0x1360b46090603 .e .e) .e)) (.n 0x1360b46090f8c (.n 0x1360b46090b8c (.n 0x1360b4609078c .e .e) .e) (.n 0x1360b46094604 .e .e))) (.n 0x1360b4609ca0c (.n 0x1360b4609c607 (.n 0x1360b4609c604 (.n 0x1360b4609c602 .e .e) .e) (.n 0x1360b4609c80c .e .e)) (.n 0x1360b4609cf8c (.n 0x1360b4609ce0c (.n 0x1360b4609cb8c .e .e) .e) (.n 0x1360b4609d20c .e .e)))))
private def dead_6_c14 : BST :=
  (.n 0x1362b45890f90 (.n 0x1361b4589080c (.n 0x1360bb707ca0c (.n 0x1360b868b138c (.n 0x1360b46690604 (.n 0x1360b46290604 .e .e) .e) (.n 0x1360bb7070b8c (.n 0x1360bb689c80c .e .e) .e)) (.n 0x1360be687ca0c (.n 0x1360be6870b8c (.n 0x1360bb7090604 .e .e) .e) (.n 0x1360be6890604 .e .e))) (.n 0x1362b45890805 (.n 0x1362b45870b10 (.n 0x13624168c120c (.n 0x1361b46070a0c .e .e) .e) (.n 0x1362b45890803 (.n 0x1362b45878a10 .e .e) .e)) (.n 0x1362b45890984 (.n 0x1362b4589080f (.n 0x1362b4589080b .e .e) .e) (.n 0x1362b45890b90 .e .e)))) (.n 0x1362b4607ce14 (.n 0x1362b46070a0b (.n 0x1362b45e90804 (.n 0x1362b4589d210 (.n 0x1362b4589c80c .e .e) .e) (.n 0x1362b46070a05 (.n 0x1362b46070a03 .e .e) .e)) (.n 0x1362b46070b94 (.n 0x1362b46070b8c (.n 0x1362b46070a0f .e .e) .e) (.n 0x1362b4607ca0c .e .e))) (.n 0x1362b46090804 (.n 0x1362b46090384 (.n 0x1362b46090202 (.n 0x1362b46090201 .e .e) .e) (.n 0x1362b46090604 .e .e)) (.n 0x1362b460b1204 (.n 0x1362b46090e04 (.n 0x1362b46090a04 .e .e) .e) (.n 0x1362b46670a04 .e .e)))))
private def dead_6_c15 : BST :=
  (.n 0x1364457690804 (.n 0x13644170b138c (.n 0x1362c468c0e14 (.n 0x1362be6870a04 (.n 0x1362bb7070a04 (.n 0x1362bb6890804 .e .e) .e) (.n 0x1362c468b1210 (.n 0x1362c168c1204 .e .e) .e)) (.n 0x1363c568c0e14 (.n 0x1363c568b1210 (.n 0x1363345870a10 .e .e) .e) (.n 0x13644168c138c .e .e))) (.n 0x13644470b120c (.n 0x1364417c7ca0c (.n 0x1364417c70b8c (.n 0x136441769c80c .e .e) .e) (.n 0x13644468c120c (.n 0x1364417c90604 .e .e) .e)) (.n 0x13644568c1204 (.n 0x1364447c70a0c (.n 0x136444769080c .e .e) .e) (.n 0x13644570b1204 .e .e)))) (.n 0x13a0b46070a0c (.n 0x1365c568b1210 (.n 0x1365c170b120c (.n 0x1365c168c120c (.n 0x1364457c70a04 .e .e) .e) (.n 0x1365c17c70a0c (.n 0x1365c1769080c .e .e) .e)) (.n 0x1365c57670a10 (.n 0x1365c570b0e14 (.n 0x1365c568c0e14 .e .e) .e) (.n 0x13a0b4589080c .e .e))) (.n 0x13e6c568c0e14 (.n 0x13e6c168c120c (.n 0x13e44168c120c (.n 0x13a2b45870a10 .e .e) .e) (.n 0x13e6c568b1210 .e .e)) (.n 0x1420b45c7c80c (.n 0x1420b4588880c (.n 0x1420b4587c90c .e .e) .e) (.n 0x1420b46070609 .e .e)))))
private def dead_6_c16 : BST :=
  (.n 0x1420b66070604 (.n 0x1420b46084f8c (.n 0x1420b4607c608 (.n 0x1420b4607460b (.n 0x1420b46070d8c (.n 0x1420b46070707 .e .e) .e) (.n 0x1420b4607c606 (.n 0x1420b46078607 .e .e) .e)) (.n 0x1420b4607cc8c (.n 0x1420b4607c98c (.n 0x1420b4607c60b .e .e) .e) (.n 0x1420b46080604 .e .e))) (.n 0x1420b46470604 (.n 0x1420b4609060b (.n 0x1420b4608cf8c (.n 0x1420b4608ce0c .e .e) .e) (.n 0x1420b460bcf8c (.n 0x1420b4609c607 .e .e) .e)) (.n 0x1420b466c0f8c (.n 0x1420b46690604 (.n 0x1420b46670b8c .e .e) .e) (.n 0x1420b6587c80c .e .e)))) (.n 0x1420b85884f8c (.n 0x1420b8587c608 (.n 0x1420b85870707 (.n 0x1420b85870609 (.n 0x1420b768c0f8c .e .e) .e) (.n 0x1420b8587c606 (.n 0x1420b85878607 .e .e) .e)) (.n 0x1420b8587cc8c (.n 0x1420b8587c98c (.n 0x1420b8587c60b .e .e) .e) (.n 0x1420b85880604 .e .e))) (.n 0x1420b85eb0f8c (.n 0x1420b85c70604 (.n 0x1420b8589c607 (.n 0x1420b8588cf8c .e .e) .e) (.n 0x1420b85e90604 (.n 0x1420b85e70b8c .e .e) .e)) (.n 0x1420b95870604 (.n 0x1420b86eb0f8c (.n 0x1420b8607c607 .e .e) .e) (.n 0x1420ba70b0f8c .e .e)))))
private def dead_6_c17 : BST :=
  (.n 0x1420be3830304 (.n 0x1420bb427c80c (.n 0x1420bb3e40608 (.n 0x1420bb385c98c (.n 0x1420bb3848604 (.n 0x1420bb3840707 .e .e) .e) (.n 0x1420bb3e40606 (.n 0x1420bb3c40607 .e .e) .e)) (.n 0x1420bb3e6480c (.n 0x1420bb3e4c80c (.n 0x1420bb3e4060b .e .e) .e) (.n 0x1420bb4040604 .e .e))) (.n 0x1420bb6e7c80c (.n 0x1420bb4e40607 (.n 0x1420bb484c604 (.n 0x1420bb467c80c .e .e) .e) (.n 0x1420bb607c607 (.n 0x1420bb5e7c80c .e .e) .e)) (.n 0x1420bc3840604 (.n 0x1420bb707c607 (.n 0x1420bb707060b .e .e) .e) (.n 0x1420bd767c80c .e .e)))) (.n 0x1420be3e30384 (.n 0x1420be384c604 (.n 0x1420be3830404 (.n 0x1420be3830384 (.n 0x1420be3830383 .e .e) .e) (.n 0x1420be383c607 (.n 0x1420be3830584 .e .e) .e)) (.n 0x1420be3e30381 (.n 0x1420be3864604 (.n 0x1420be385c607 .e .e) .e) (.n 0x1420be3e30382 .e .e))) (.n 0x1420be4830384 (.n 0x1420be3e70607 (.n 0x1420be3e50607 (.n 0x1420be3e40607 .e .e) .e) (.n 0x1420be4270604 .e .e)) (.n 0x1420be607c607 (.n 0x1420be5e70604 (.n 0x1420be587c607 .e .e) .e) (.n 0x1420be6670604 .e .e)))))
private def dead_6_c18 : BST :=
  (.n 0x1422b46070304 (.n 0x1422417c70607 (.n 0x1420be7a70604 (.n 0x1420be707c607 (.n 0x1420be6e70604 (.n 0x1420be687c607 .e .e) .e) (.n 0x1420be767c607 (.n 0x1420be7470604 .e .e) .e)) (.n 0x1421b85870607 (.n 0x1421b46070607 (.n 0x1420c07c70604 .e .e) .e) (.n 0x1421bb3840607 .e .e))) (.n 0x1422b45884f90 (.n 0x1422b45870b93 (.n 0x1422b45870904 (.n 0x1422b4587080a .e .e) .e) (.n 0x1422b45880804 (.n 0x1422b45878807 .e .e) .e)) (.n 0x1422b45e70b90 (.n 0x1422b45c70804 (.n 0x1422b45890984 .e .e) .e) (.n 0x1422b45e90804 .e .e)))) (.n 0x1422b46084e04 (.n 0x1422b46070984 (.n 0x1422b46070587 (.n 0x1422b46070385 (.n 0x1422b46070383 .e .e) .e) (.n 0x1422b46070787 (.n 0x1422b4607060b .e .e) .e)) (.n 0x1422b4607c607 (.n 0x1422b46070c84 (.n 0x1422b46070b87 .e .e) .e) (.n 0x1422b4607ce07 .e .e))) (.n 0x1422b65870804 (.n 0x1422b46670a04 (.n 0x1422b460bce04 (.n 0x1422b46090384 .e .e) .e) (.n 0x1422b466c0e04 .e .e)) (.n 0x1422b85870383 (.n 0x1422b85870304 (.n 0x1422b768c0e04 .e .e) .e) (.n 0x1422b85870787 .e .e)))))
private def dead_6_c19 : BST :=
  (.n 0x1422bb4840384 (.n 0x1422ba70b0e04 (.n 0x1422b85890384 (.n 0x1422b8587c607 (.n 0x1422b85870c84 (.n 0x1422b85870b87 .e .e) .e) (.n 0x1422b85884e04 (.n 0x1422b8587ce07 .e .e) .e)) (.n 0x1422b86070384 (.n 0x1422b85eb0e04 (.n 0x1422b85e70a04 .e .e) .e) (.n 0x1422b86eb0e04 .e .e))) (.n 0x1422bb385c807 (.n 0x1422bb3840787 (.n 0x1422bb3840383 (.n 0x1422bb3840304 .e .e) .e) (.n 0x1422bb3850984 (.n 0x1422bb384c804 .e .e) .e)) (.n 0x1422bb3e70807 (.n 0x1422bb3e40607 (.n 0x1422bb3864804 .e .e) .e) (.n 0x1422bb4270804 .e .e)))) (.n 0x1422be5870384 (.n 0x1422be381c201 (.n 0x1422bb6e70804 (.n 0x1422bb6070384 (.n 0x1422bb5e70804 .e .e) .e) (.n 0x1422bd7670804 (.n 0x1422bb7070384 .e .e) .e)) (.n 0x1422be3840384 (.n 0x1422be3830384 (.n 0x1422be381c202 .e .e) .e) (.n 0x1422be3850384 .e .e))) (.n 0x1422c17c70384 (.n 0x1422be7070384 (.n 0x1422be6870384 (.n 0x1422be6070384 .e .e) .e) (.n 0x1422be7670384 .e .e)) (.n 0x1422c47670807 (.n 0x1422c470b0e07 (.n 0x1422c468c0e07 .e .e) .e) (.n 0x1423345870807 .e .e)))))
private def dead_6_c20 : BST :=
  (.n 0x1460b85870607 (.n 0x1426c170b0f8c (.n 0x1425c17c70607 (.n 0x1424417c7c607 (.n 0x1423c57670807 (.n 0x1423c570b0e07 .e .e) .e) (.n 0x1424457c70384 (.n 0x1424447c70607 .e .e) .e)) (.n 0x1425c57670807 (.n 0x1425c570b0e07 (.n 0x1425c568c0e07 .e .e) .e) (.n 0x1426c168c0f8c .e .e))) (.n 0x1426c568c0e04 (.n 0x1426c468c0e0c (.n 0x1426c17c70604 (.n 0x1426c1767c80c .e .e) .e) (.n 0x1426c4767080c (.n 0x1426c470b0e0c .e .e) .e)) (.n 0x1427c168c0e0c (.n 0x1426c57670804 (.n 0x1426c570b0e04 .e .e) .e) (.n 0x1460b46070607 .e .e)))) (.n 0x14e0b4587c80c (.n 0x14a6c1767080c (.n 0x14a4417c70607 (.n 0x1462b45870807 (.n 0x1460bb3840607 .e .e) .e) (.n 0x14a6c170b0e0c (.n 0x14a6c168c0e0c .e .e) .e)) (.n 0x14a84570b0e07 (.n 0x14a84568c0e07 (.n 0x14a8417c70607 .e .e) .e) (.n 0x14a8457670807 .e .e))) (.n 0x1520b4589c80c (.n 0x14e0bb3840604 (.n 0x14e0b85870604 (.n 0x14e0b46070604 .e .e) .e) (.n 0x14e2b45870804 .e .e)) (.n 0x1520b46090604 (.n 0x1520b4607ca0c (.n 0x1520b46070b8c .e .e) .e) (.n 0x1522b45870b90 .e .e)))))
private def dead_6_c21 : BST :=
  (.n 0x15a0b4605c606 (.n 0x152941767080c (.n 0x15284568c0e04 (.n 0x15284170b0f8c (.n 0x15284168c0f8c (.n 0x1522b46070a04 .e .e) .e) (.n 0x1528417c70604 (.n 0x152841767c80c .e .e) .e)) (.n 0x15294168c0e0c (.n 0x1528457670804 (.n 0x15284570b0e04 .e .e) .e) (.n 0x15294170b0e0c .e .e))) (.n 0x15a0b46050609 (.n 0x15a0b4585c90c (.n 0x15684168c0e0c (.n 0x15294568b0e10 .e .e) .e) (.n 0x15a0b45c5c80c (.n 0x15a0b4586880c .e .e) .e)) (.n 0x15a0b4605460b (.n 0x15a0b46050707 (.n 0x15a0b4605060a .e .e) .e) (.n 0x15a0b46058607 .e .e)))) (.n 0x15a0b4609c607 (.n 0x15a0b4606ca0c (.n 0x15a0b4605c98c (.n 0x15a0b4605c60b (.n 0x15a0b4605c608 .e .e) .e) (.n 0x15a0b46064b8c (.n 0x15a0b46060604 .e .e) .e)) (.n 0x15a0b4608ca0c (.n 0x15a0b46084b8c (.n 0x15a0b4606cb8c .e .e) .e) (.n 0x15a0b4609060b .e .e))) (.n 0x15a0b466c0b8c (.n 0x15a0b4667ca0c (.n 0x15a0b46450604 (.n 0x15a0b460bcb8c .e .e) .e) (.n 0x15a0b46690604 .e .e)) (.n 0x15a0b768c0b8c (.n 0x15a0b66050604 (.n 0x15a0b6585c80c .e .e) .e) (.n 0x15a0b85850609 .e .e)))))
private def dead_6_c22 : BST :=
  (.n 0x15a0bb2c40607 (.n 0x15a0b85c50604 (.n 0x15a0b85860604 (.n 0x15a0b8585c608 (.n 0x15a0b8585c606 (.n 0x15a0b85858607 .e .e) .e) (.n 0x15a0b8585c98c (.n 0x15a0b8585c60b .e .e) .e)) (.n 0x15a0b85884b8c (.n 0x15a0b8586cb8c (.n 0x15a0b85864b8c .e .e) .e) (.n 0x15a0b8589c607 .e .e))) (.n 0x15a0b95850604 (.n 0x15a0b85eb0b8c (.n 0x15a0b85e90604 (.n 0x15a0b85e7ca0c .e .e) .e) (.n 0x15a0b86eb0b8c (.n 0x15a0b8605c607 .e .e) .e)) (.n 0x15a0bb2840707 (.n 0x15a0bb2840609 (.n 0x15a0ba70b0b8c .e .e) .e) (.n 0x15a0bb2848604 .e .e)))) (.n 0x15a0bb4e40607 (.n 0x15a0bb325c80c (.n 0x15a0bb2e4060b (.n 0x15a0bb2e40608 (.n 0x15a0bb2e40606 .e .e) .e) (.n 0x15a0bb3040604 (.n 0x15a0bb2e4c80c .e .e) .e)) (.n 0x15a0bb425c80c (.n 0x15a0bb3e5098c (.n 0x15a0bb365c80c .e .e) .e) (.n 0x15a0bb484c604 .e .e))) (.n 0x15a0bb705c607 (.n 0x15a0bb6e5c80c (.n 0x15a0bb605c607 (.n 0x15a0bb5e5c80c .e .e) .e) (.n 0x15a0bb705060b .e .e)) (.n 0x15a0be2830304 (.n 0x15a0bd765c80c (.n 0x15a0bc2840604 .e .e) .e) (.n 0x15a0be2830383 .e .e)))))
private def dead_6_c23 : BST :=
  (.n 0x15a0be705c607 (.n 0x15a0be385c607 (.n 0x15a0be2e30382 (.n 0x15a0be283c607 (.n 0x15a0be2830584 (.n 0x15a0be2830404 .e .e) .e) (.n 0x15a0be2e30381 (.n 0x15a0be284c604 .e .e) .e)) (.n 0x15a0be2e50607 (.n 0x15a0be2e40607 (.n 0x15a0be2e30384 .e .e) .e) (.n 0x15a0be3250604 .e .e))) (.n 0x15a0be605c607 (.n 0x15a0be4830384 (.n 0x15a0be4250604 (.n 0x15a0be3e50607 .e .e) .e) (.n 0x15a0be5e50604 (.n 0x15a0be585c607 .e .e) .e)) (.n 0x15a0be685c607 (.n 0x15a0be685060b (.n 0x15a0be6650604 .e .e) .e) (.n 0x15a0be6e50604 .e .e)))) (.n 0x15a2b45858807 (.n 0x15a1b85850607 (.n 0x15a0be7a50604 (.n 0x15a0be765c607 (.n 0x15a0be7450604 .e .e) .e) (.n 0x15a1b46050607 (.n 0x15a0c07c50604 .e .e) .e)) (.n 0x15a2b4585080a (.n 0x15a2417c50607 (.n 0x15a1bb2840607 .e .e) .e) (.n 0x15a2b45850904 .e .e))) (.n 0x15a2b45c50804 (.n 0x15a2b4587ca13 (.n 0x15a2b45864b90 (.n 0x15a2b45860804 .e .e) .e) (.n 0x15a2b45890984 .e .e)) (.n 0x15a2b46050304 (.n 0x15a2b45e90804 (.n 0x15a2b45e7ca10 .e .e) .e) (.n 0x15a2b46050383 .e .e)))))
private def dead_6_c24 : BST :=
  (.n 0x15a2b85864a04 (.n 0x15a2b460bca04 (.n 0x15a2b4605ca07 (.n 0x15a2b46050787 (.n 0x15a2b4605060b (.n 0x15a2b46050587 .e .e) .e) (.n 0x15a2b4605c607 (.n 0x15a2b46050984 .e .e) .e)) (.n 0x15a2b46084a04 (.n 0x15a2b4607ca07 (.n 0x15a2b46064a04 .e .e) .e) (.n 0x15a2b46090384 .e .e))) (.n 0x15a2b85850383 (.n 0x15a2b65850804 (.n 0x15a2b466c0a04 (.n 0x15a2b46670a04 .e .e) .e) (.n 0x15a2b85850304 (.n 0x15a2b768c0a04 .e .e) .e)) (.n 0x15a2b8585c607 (.n 0x15a2b85850984 (.n 0x15a2b85850787 .e .e) .e) (.n 0x15a2b8585ca07 .e .e)))) (.n 0x15a2bb2840787 (.n 0x15a2b86050384 (.n 0x15a2b85890384 (.n 0x15a2b85884a04 (.n 0x15a2b8587ca07 .e .e) .e) (.n 0x15a2b85eb0a04 (.n 0x15a2b85e70a04 .e .e) .e)) (.n 0x15a2bb2840304 (.n 0x15a2ba70b0a04 (.n 0x15a2b86eb0a04 .e .e) .e) (.n 0x15a2bb2840383 .e .e))) (.n 0x15a2bb3e50807 (.n 0x15a2bb2e50807 (.n 0x15a2bb2e40607 (.n 0x15a2bb284c804 .e .e) .e) (.n 0x15a2bb3850984 (.n 0x15a2bb3250804 .e .e) .e)) (.n 0x15a2bb5e50804 (.n 0x15a2bb4840384 (.n 0x15a2bb4250804 .e .e) .e) (.n 0x15a2bb6050384 .e .e)))))
private def dead_6_c25 : BST :=
  (.n 0x15a4447c50607 (.n 0x15a2be7050384 (.n 0x15a2be2840384 (.n 0x15a2be281c201 (.n 0x15a2bd7650804 (.n 0x15a2bb7050384 .e .e) .e) (.n 0x15a2be2830384 (.n 0x15a2be281c202 .e .e) .e)) (.n 0x15a2be6050384 (.n 0x15a2be5850384 (.n 0x15a2be3850384 .e .e) .e) (.n 0x15a2be6850384 .e .e))) (.n 0x15a3345850807 (.n 0x15a2c468c0a07 (.n 0x15a2c17c50384 (.n 0x15a2be7650384 .e .e) .e) (.n 0x15a2c47650807 (.n 0x15a2c470b0a07 .e .e) .e)) (.n 0x15a3c57650807 (.n 0x15a3c570b0a07 (.n 0x15a3c568c0a07 .e .e) .e) (.n 0x15a4417c5c607 .e .e)))) (.n 0x15a6c470b0a0c (.n 0x15a6c168c0b8c (.n 0x15a5c568c0a07 (.n 0x15a5c17c50607 (.n 0x15a4457c50384 .e .e) .e) (.n 0x15a5c57650807 (.n 0x15a5c570b0a07 .e .e) .e)) (.n 0x15a6c17c50604 (.n 0x15a6c1765c80c (.n 0x15a6c170b0b8c .e .e) .e) (.n 0x15a6c468c0a0c .e .e))) (.n 0x15a7c168c0a0c (.n 0x15a6c570b0a04 (.n 0x15a6c568c0a04 (.n 0x15a6c4765080c .e .e) .e) (.n 0x15a6c57650804 .e .e)) (.n 0x15a84468c0607 (.n 0x15a8417c30384 (.n 0x15a84168c060b .e .e) .e) (.n 0x15a84470b0607 .e .e)))))
private def dead_6_c26 : BST :=
  (.n 0x1660b4585c80c (.n 0x1624417c50607 (.n 0x15a9417640607 (.n 0x15a8457640384 (.n 0x15a84570b0384 (.n 0x15a84568c0384 .e .e) .e) (.n 0x15a94170b0607 (.n 0x15a94168c0607 .e .e) .e)) (.n 0x15e0bb2840607 (.n 0x15e0b85850607 (.n 0x15e0b46050607 .e .e) .e) (.n 0x15e2b45850807 .e .e))) (.n 0x1628417640607 (.n 0x1626c1765080c (.n 0x1626c170b0a0c (.n 0x1626c168c0a0c .e .e) .e) (.n 0x16284170b0607 (.n 0x16284168c0607 .e .e) .e)) (.n 0x162b4570b0a07 (.n 0x162b4568c0a07 (.n 0x162b417c50607 .e .e) .e) (.n 0x162b457650807 .e .e)))) (.n 0x16a2b46070a04 (.n 0x16a0b46070b8c (.n 0x1660bb2840604 (.n 0x1660b85850604 (.n 0x1660b46050604 .e .e) .e) (.n 0x16a0b4589c80c (.n 0x1662b45850804 .e .e) .e)) (.n 0x16a2b4587ca10 (.n 0x16a0b46090604 (.n 0x16a0b4607ca0c .e .e) .e) (.n 0x16a2b45890804 .e .e))) (.n 0x16ab4568c0a04 (.n 0x16ab41765c80c (.n 0x16ab4170b0b8c (.n 0x16ab4168c0b8c .e .e) .e) (.n 0x16ab417c50604 .e .e)) (.n 0x16ac4168c0a0c (.n 0x16ab457650804 (.n 0x16ab4570b0a04 .e .e) .e) (.n 0x16ac4170b0a0c .e .e)))))
private def dead_6_c27 : BST :=
  (.n 0x1720b46030587 (.n 0x1720b458ac80c (.n 0x1720b45840707 (.n 0x1720b45840609 (.n 0x16eb4168c0a0c (.n 0x16ac4568b0a10 .e .e) .e) (.n 0x1720b4584060b (.n 0x1720b4584060a .e .e) .e)) (.n 0x1720b4588c80c (.n 0x1720b4586c80c (.n 0x1720b45848604 .e .e) .e) (.n 0x1720b4589c98c .e .e))) (.n 0x1720b46030385 (.n 0x1720b46030304 (.n 0x1720b45e9c80c (.n 0x1720b45c40604 .e .e) .e) (.n 0x1720b46030384 (.n 0x1720b46030383 .e .e) .e)) (.n 0x1720b46030582 (.n 0x1720b46030581 (.n 0x1720b46030404 .e .e) .e) (.n 0x1720b46030584 .e .e)))) (.n 0x1720b4609c607 (.n 0x1720b46064604 (.n 0x1720b4604c604 (.n 0x1720b4604060b (.n 0x1720b4603c607 .e .e) .e) (.n 0x1720b4605c607 (.n 0x1720b4605060b .e .e) .e)) (.n 0x1720b46084604 (.n 0x1720b4607c607 (.n 0x1720b4607060b .e .e) .e) (.n 0x1720b4609060b .e .e))) (.n 0x1720b466c0604 (.n 0x1720b460bc604 (.n 0x1720b460b060b (.n 0x1720b460a4604 .e .e) .e) (.n 0x1720b46690604 .e .e)) (.n 0x1720b85830304 (.n 0x1720b768c0604 (.n 0x1720b65840604 .e .e) .e) (.n 0x1720b85830383 .e .e)))))
private def dead_6_c28 : BST :=
  (.n 0x1720bb203c607 (.n 0x1720b85e90604 (.n 0x1720b85864604 (.n 0x1720b8583c607 (.n 0x1720b85830584 (.n 0x1720b85830404 .e .e) .e) (.n 0x1720b8585c607 (.n 0x1720b8584c604 .e .e) .e)) (.n 0x1720b8589c607 (.n 0x1720b85884604 (.n 0x1720b8587c607 .e .e) .e) (.n 0x1720b858a4604 .e .e))) (.n 0x1720bb2030304 (.n 0x1720b868b060b (.n 0x1720b86030384 (.n 0x1720b85eb0604 .e .e) .e) (.n 0x1720ba70b0604 (.n 0x1720b86eb0604 .e .e) .e)) (.n 0x1720bb2030404 (.n 0x1720bb2030384 (.n 0x1720bb2030383 .e .e) .e) (.n 0x1720bb2030584 .e .e)))) (.n 0x1720bb684060b (.n 0x1720bb484c604 (.n 0x1720bb3240604 (.n 0x1720bb2e40607 (.n 0x1720bb2640604 .e .e) .e) (.n 0x1720bb4240604 (.n 0x1720bb3e40607 .e .e) .e)) (.n 0x1720bb5e40604 (.n 0x1720bb5240604 (.n 0x1720bb4e40607 .e .e) .e) (.n 0x1720bb6030384 .e .e))) (.n 0x1720be181c202 (.n 0x1720bd7640604 (.n 0x1720bb7030384 (.n 0x1720bb6e40604 .e .e) .e) (.n 0x1720be181c201 .e .e)) (.n 0x1720be3830384 (.n 0x1720be2830384 (.n 0x1720be2030384 .e .e) .e) (.n 0x1720be4830384 .e .e)))))
private def dead_6_c29 : BST :=
  (.n 0x1722b4589c807 (.n 0x1722b45840384 (.n 0x17224168c0607 (.n 0x1720be7030384 (.n 0x1720be6830384 (.n 0x1720be6030384 .e .e) .e) (.n 0x1721b45840607 (.n 0x1720be7630384 .e .e) .e)) (.n 0x1722b45840304 (.n 0x1722417640607 (.n 0x17224170b0607 .e .e) .e) (.n 0x1722b45840383 .e .e))) (.n 0x1722b4585c807 (.n 0x1722b4584060b (.n 0x1722b45840587 (.n 0x1722b45840385 .e .e) .e) (.n 0x1722b4584c804 (.n 0x1722b45840787 .e .e) .e)) (.n 0x1722b45884804 (.n 0x1722b4587c807 (.n 0x1722b45864804 .e .e) .e) (.n 0x1722b45890984 .e .e)))) (.n 0x1722b460b0384 (.n 0x1722b46030384 (.n 0x1722b45eb0804 (.n 0x1722b45e90804 (.n 0x1722b458a4804 .e .e) .e) (.n 0x1722b4601c202 (.n 0x1722b4601c201 .e .e) .e)) (.n 0x1722b46070384 (.n 0x1722b46050384 (.n 0x1722b46040384 .e .e) .e) (.n 0x1722b46090384 .e .e))) (.n 0x1722b85840384 (.n 0x1722b8581c202 (.n 0x1722b8581c201 (.n 0x1722b768b0804 .e .e) .e) (.n 0x1722b85830384 .e .e)) (.n 0x1722b85890384 (.n 0x1722b85870384 (.n 0x1722b85850384 .e .e) .e) (.n 0x1722b868b0384 .e .e)))))
private def dead_6_c30 : BST :=
  (.n 0x1725c170b0607 (.n 0x1722c468b0807 (.n 0x1722bb5840384 (.n 0x1722bb2840384 (.n 0x1722bb2030384 (.n 0x1722bb201c202 .e .e) .e) (.n 0x1722bb4840384 (.n 0x1722bb3840384 .e .e) .e)) (.n 0x1722c170b0384 (.n 0x1722c168c0384 (.n 0x1722bb6840384 .e .e) .e) (.n 0x1722c17640384 .e .e))) (.n 0x1724447640607 (.n 0x1724417c30384 (.n 0x17244168c060b (.n 0x1723c568b0807 .e .e) .e) (.n 0x17244470b0607 (.n 0x17244468c0607 .e .e) .e)) (.n 0x1724457640384 (.n 0x17244570b0384 (.n 0x17244568c0384 .e .e) .e) (.n 0x1725c168c0607 .e .e)))) (.n 0x17284568c0384 (.n 0x1726c468b080c (.n 0x1726c168c0604 (.n 0x1725c568b0807 (.n 0x1725c17640607 .e .e) .e) (.n 0x1726c17640604 (.n 0x1726c170b0604 .e .e) .e)) (.n 0x17284168c060b (.n 0x1727c168b080c (.n 0x1726c568b0804 .e .e) .e) (.n 0x1728417c30384 .e .e))) (.n 0x1729417640607 (.n 0x17294168c0607 (.n 0x1728457640384 (.n 0x17284570b0384 .e .e) .e) (.n 0x17294170b0607 .e .e)) (.n 0x172a4170b0604 (.n 0x172a4168c0604 (.n 0x17294568b0807 .e .e) .e) (.n 0x172a417640604 .e .e)))))
private def dead_6_c31 : BST :=
  (.n 0x17a84170b0607 (.n 0x172d4168c0604 (.n 0x172b457640384 (.n 0x172b417c30384 (.n 0x172b4168c060b (.n 0x172ac168b080c .e .e) .e) (.n 0x172b4570b0384 (.n 0x172b4568c0384 .e .e) .e)) (.n 0x172c417640607 (.n 0x172c4170b0607 (.n 0x172c4168c0607 .e .e) .e) (.n 0x172c4568b0807 .e .e))) (.n 0x17a44168c0607 (.n 0x172d4568b0804 (.n 0x172d417640604 (.n 0x172d4170b0604 .e .e) .e) (.n 0x1760b45840607 (.n 0x172dc168b080c .e .e) .e)) (.n 0x17a6c168b080c (.n 0x17a4417640607 (.n 0x17a44170b0607 .e .e) .e) (.n 0x17a84168c0607 .e .e)))) (.n 0x17e0b45840604 (.n 0x17ad4168b080c (.n 0x17ab4168c0607 (.n 0x17aa4168b080c (.n 0x17a8417640607 .e .e) .e) (.n 0x17ab417640607 (.n 0x17ab4170b0607 .e .e) .e)) (.n 0x17ae417640607 (.n 0x17ae4170b0607 (.n 0x17ae4168c0607 .e .e) .e) (.n 0x17ae4568b0807 .e .e))) (.n 0x182e4170b0604 (.n 0x1822b45890804 (.n 0x1820b46090604 (.n 0x1820b4589c80c .e .e) .e) (.n 0x182e4168c0604 .e .e)) (.n 0x182f4168b080c (.n 0x182e4568b0804 (.n 0x182e417640604 .e .e) .e) (.n 0x186e4168b080c .e .e)))))
private def dead_6 : BST :=
  (.n 0x1420b4607060a (.n 0x1222b46070b07 (.n 0x1220be427ca0c (.n 0x1220b8589d18c (.n 0x1220b4609d18c dead_6_c0 dead_6_c1) (.n 0x1220bb4e4060b dead_6_c2 dead_6_c3)) (.n 0x1222385890608 (.n 0x1220be7a90604 dead_6_c4 dead_6_c5) (.n 0x12223e4850607 dead_6_c6 dead_6_c7))) (.n 0x1223be3850607 (.n 0x1222bb3c50807 (.n 0x1222b85870c04 dead_6_c8 dead_6_c9) (.n 0x1222be4270a04 dead_6_c10 dead_6_c11)) (.n 0x1360b460b138c (.n 0x1320b4607ca0c dead_6_c12 dead_6_c13) (.n 0x1362b868b1204 dead_6_c14 dead_6_c15)))) (.n 0x15a2b46050385 (.n 0x1423c568c0e07 (.n 0x1420be687060b (.n 0x1420bb3840609 dead_6_c16 dead_6_c17) (.n 0x1422b85870984 dead_6_c18 dead_6_c19)) (.n 0x15a0b85850707 (.n 0x1522b45890804 dead_6_c20 dead_6_c21) (.n 0x15a0be2830384 dead_6_c22 dead_6_c23))) (.n 0x1720b85830384 (.n 0x15a8447640607 (.n 0x15a2bb6e50804 dead_6_c24 dead_6_c25) (.n 0x16ac41765080c dead_6_c26 dead_6_c27)) (.n 0x1722bb201c201 (.n 0x1720be5830384 dead_6_c28 dead_6_c29) (.n 0x172a4568b0804 dead_6_c30 dead_6_c31)))))
private def dead_7_c0 : BST :=
  (.n 0x1222bb3850984 (.n 0x1222346090607 (.n 0x1220bb484c604 (.n 0x1220b46690604 (.n 0x1220b4609c607 (.n 0x1220b4609060b .e .e) .e) (.n 0x1220b85e90604 (.n 0x1220b8589c607 .e .e) .e)) (.n 0x1220be3e50607 (.n 0x1220be385c607 (.n 0x1220bb4e40607 .e .e) .e) (.n 0x1220be4830384 .e .e))) (.n 0x1222b45e90804 (.n 0x12223e3850607 (.n 0x12223b4840607 (.n 0x1222385890607 .e .e) .e) (.n 0x1222b45890984 .e .e)) (.n 0x1222b85890384 (.n 0x1222b46670a04 (.n 0x1222b46090384 .e .e) .e) (.n 0x1222b85e70a04 .e .e)))) (.n 0x1420b8587c607 (.n 0x1360b46090604 (.n 0x1360b4589c80c (.n 0x1222be3850384 (.n 0x1222bb4840384 .e .e) .e) (.n 0x1360b4607ca0c (.n 0x1360b46070b8c .e .e) .e)) (.n 0x1420b4607060b (.n 0x1362b46070a04 (.n 0x1362b45890804 .e .e) .e) (.n 0x1420b4607c607 .e .e))) (.n 0x1422bb3840384 (.n 0x1422b46070384 (.n 0x1420be3830384 (.n 0x1420bb3e40607 .e .e) .e) (.n 0x1422b85870384 .e .e)) (.n 0x15a0b8585c607 (.n 0x15a0b4605c607 (.n 0x15a0b4605060b .e .e) .e) (.n 0x15a0bb2e40607 .e .e)))))
private def dead_7_c1 : BST :=
  (.n 0x9105a2c484460b (.n 0x9105a2c385c90c (.n 0x1720b85830384 (.n 0x15a2bb2840384 (.n 0x15a2b85850384 (.n 0x15a2b46050384 .e .e) .e) (.n 0x1720b46030384 (.n 0x1720b4584060b .e .e) .e)) (.n 0x9105a2c385098e (.n 0x1722b45840384 (.n 0x1720bb2030384 .e .e) .e) (.n 0x9105a2c385898c .e .e))) (.n 0x9105a2c405c80c (.n 0x9105a2c3e5090c (.n 0x9105a2c3c5098c (.n 0x9105a2c386880c .e .e) .e) (.n 0x9105a2c3e6080c .e .e)) (.n 0x9105a2c484060a (.n 0x9105a2c4840609 (.n 0x9105a2c445080c .e .e) .e) (.n 0x9105a2c4840707 .e .e)))) (.n 0x9105a2c4c40607 (.n 0x9105a2c485c98c (.n 0x9105a2c484c605 (.n 0x9105a2c484c603 (.n 0x9105a2c4848604 .e .e) .e) (.n 0x9105a2c484c78c (.n 0x9105a2c484c60b .e .e) .e)) (.n 0x9105a2c488c80c (.n 0x9105a2c487c98c (.n 0x9105a2c486c80c .e .e) .e) (.n 0x9105a2c4a4060b .e .e))) (.n 0x9105a2c4e4c80c (.n 0x9105a2c4e40608 (.n 0x9105a2c4e40607 (.n 0x9105a2c4e40606 .e .e) .e) (.n 0x9105a2c4e4060b .e .e)) (.n 0x9105a2c4e8480c (.n 0x9105a2c4e6c80c (.n 0x9105a2c4e6480c .e .e) .e) (.n 0x9105a2c4e8c80c .e .e)))))
private def dead_7_c2 : BST :=
  (.n 0x9105a2f4e9080c (.n 0x9105a2f385880c (.n 0x9105a2d484c604 (.n 0x9105a2c569080c (.n 0x9105a2c529c80c (.n 0x9105a2c5040604 .e .e) .e) (.n 0x9105a2d484060b (.n 0x9105a2c569c80c .e .e) .e)) (.n 0x9105a2e4840604 (.n 0x9105a2e3e5080c (.n 0x9105a2e385c80c .e .e) .e) (.n 0x9105a2f385080e .e .e))) (.n 0x9105a2f484078c (.n 0x9105a2f4840605 (.n 0x9105a2f4840603 (.n 0x9105a2f3c5080c .e .e) .e) (.n 0x9105a2f484060b .e .e)) (.n 0x9105a2f485c80c (.n 0x9105a2f484c604 (.n 0x9105a2f4844604 .e .e) .e) (.n 0x9105a2f487c80c .e .e)))) (.n 0x9105a303860604 (.n 0x9105a303858607 (.n 0x9105a30385060a (.n 0x9105a303850609 (.n 0x9105a2f589c80c .e .e) .e) (.n 0x9105a30385460b (.n 0x9105a303850707 .e .e) .e)) (.n 0x9105a30385c60b (.n 0x9105a30385c608 (.n 0x9105a30385c606 .e .e) .e) (.n 0x9105a30385c98c .e .e))) (.n 0x9105a303a5c607 (.n 0x9105a30386cb8c (.n 0x9105a30386ca0c (.n 0x9105a303864b8c .e .e) .e) (.n 0x9105a303a5060b .e .e)) (.n 0x9105a303e50608 (.n 0x9105a303e50606 (.n 0x9105a303c50607 .e .e) .e) (.n 0x9105a303e5060b .e .e)))))
private def dead_7_c3 : BST :=
  (.n 0x9105a30485060b (.n 0x9105a304830385 (.n 0x9105a30427ca0c (.n 0x9105a303e64a0c (.n 0x9105a303e5c607 (.n 0x9105a303e54607 .e .e) .e) (.n 0x9105a304270b8c (.n 0x9105a304050604 .e .e) .e)) (.n 0x9105a304830304 (.n 0x9105a30467ca0c (.n 0x9105a304670a0c .e .e) .e) (.n 0x9105a304830383 .e .e))) (.n 0x9105a304830587 (.n 0x9105a304830582 (.n 0x9105a304830581 (.n 0x9105a304830404 .e .e) .e) (.n 0x9105a304830584 .e .e)) (.n 0x9105a30484060b (.n 0x9105a30483c607 (.n 0x9105a304834384 .e .e) .e) (.n 0x9105a30484c604 .e .e)))) (.n 0x9105a304e40607 (.n 0x9105a304884604 (.n 0x9105a30487060b (.n 0x9105a304864604 (.n 0x9105a30485c607 .e .e) .e) (.n 0x9105a30487c607 .e .e)) (.n 0x9105a304e30382 (.n 0x9105a304e30381 (.n 0x9105a304a30384 .e .e) .e) (.n 0x9105a304e30384 .e .e))) (.n 0x9105a304e90607 (.n 0x9105a304e70607 (.n 0x9105a304e5c607 (.n 0x9105a304e50607 .e .e) .e) (.n 0x9105a304e7c607 .e .e)) (.n 0x9105a30589c607 (.n 0x9105a30589060b (.n 0x9105a305290604 .e .e) .e) (.n 0x9105a305e70b8c .e .e)))))
private def dead_7_c4 : BST :=
  (.n 0x9105a336070b8c (.n 0x9105a333e70a0c (.n 0x9105a333850604 (.n 0x9105a314830384 (.n 0x9105a31385060b (.n 0x9105a305e90604 .e .e) .e) (.n 0x9105a333850603 (.n 0x9105a323850604 .e .e) .e)) (.n 0x9105a33385078c (.n 0x9105a33385060b (.n 0x9105a333850605 .e .e) .e) (.n 0x9105a33385ca0c .e .e))) (.n 0x9105a33484c604 (.n 0x9105a334830384 (.n 0x9105a334830202 (.n 0x9105a334830201 .e .e) .e) (.n 0x9105a334840604 .e .e)) (.n 0x9105a335890604 (.n 0x9105a334870604 (.n 0x9105a334850604 .e .e) .e) (.n 0x9105a335e90604 .e .e)))) (.n 0x9105bb4589c80c (.n 0x9105ab33850604 (.n 0x9105aac484c604 (.n 0x9105a336090604 (.n 0x9105a33607ca0c .e .e) .e) (.n 0x9105ab04830384 (.n 0x9105aaf4840604 .e .e) .e)) (.n 0x9105b2c4840604 (.n 0x9105b2c3e5080c (.n 0x9105b2c385c80c .e .e) .e) (.n 0x9105b303850604 .e .e))) (.n 0x9105c2c3850707 (.n 0x9105bb46090604 (.n 0x9105bb4607ca0c (.n 0x9105bb46070b8c .e .e) .e) (.n 0x9105c2c3850609 .e .e)) (.n 0x9105c2c385c608 (.n 0x9105c2c385c606 (.n 0x9105c2c3858607 .e .e) .e) (.n 0x9105c2c385c60b .e .e)))))
private def dead_7_c5 : BST :=
  (.n 0x9105c2c485c607 (.n 0x9105c2c4050604 (.n 0x9105c2c3e50608 (.n 0x9105c2c386cb8c (.n 0x9105c2c3864b8c (.n 0x9105c2c3860604 .e .e) .e) (.n 0x9105c2c3e50606 (.n 0x9105c2c3c50607 .e .e) .e)) (.n 0x9105c2c3e5c607 (.n 0x9105c2c3e5098c (.n 0x9105c2c3e5060b .e .e) .e) (.n 0x9105c2c3e64a0c .e .e))) (.n 0x9105c2c4830383 (.n 0x9105c2c467ca0c (.n 0x9105c2c427ca0c (.n 0x9105c2c4270b8c .e .e) .e) (.n 0x9105c2c4830304 .e .e)) (.n 0x9105c2c483c607 (.n 0x9105c2c4830584 (.n 0x9105c2c4830404 .e .e) .e) (.n 0x9105c2c484c604 .e .e)))) (.n 0x9105c2c4e70607 (.n 0x9105c2c4e30382 (.n 0x9105c2c4884604 (.n 0x9105c2c487c607 (.n 0x9105c2c4864604 .e .e) .e) (.n 0x9105c2c4e30381 .e .e)) (.n 0x9105c2c4e50607 (.n 0x9105c2c4e40607 (.n 0x9105c2c4e30384 .e .e) .e) (.n 0x9105c2c4e5c607 .e .e))) (.n 0x9105c2e3850604 (.n 0x9105c2c5290604 (.n 0x9105c2c4e90607 (.n 0x9105c2c4e7c607 .e .e) .e) (.n 0x9105c2d4830384 .e .e)) (.n 0x9105c2f385ca0c (.n 0x9105c2f385078c (.n 0x9105c2f3850603 .e .e) .e) (.n 0x9105c2f3e70a0c .e .e)))))
private def dead_7_c6 : BST :=
  (.n 0x9105d385870b8c (.n 0x9105c304830384 (.n 0x9105c2f5870b8c (.n 0x9105c2f4840604 (.n 0x9105c2f4830384 (.n 0x9105c2f4830202 .e .e) .e) (.n 0x9105c2f4870604 (.n 0x9105c2f4850604 .e .e) .e)) (.n 0x9105c30385c607 (.n 0x9105c2f5890604 (.n 0x9105c2f587ca0c .e .e) .e) (.n 0x9105c303e50607 .e .e))) (.n 0x9105c375870b8c (.n 0x9105c34589c607 (.n 0x9105c34589060b (.n 0x9105c333850604 .e .e) .e) (.n 0x9105c345e90604 .e .e)) (.n 0x9105cac3850604 (.n 0x9105c375890604 (.n 0x9105c37587ca0c .e .e) .e) (.n 0x9105d345890604 .e .e)))) (.n 0x9105d9c2e4060b (.n 0x9105d9c284c603 (.n 0x9105d9c2840609 (.n 0x9105d385890604 (.n 0x9105d38587ca0c .e .e) .e) (.n 0x9105d9c2848604 (.n 0x9105d9c2840707 .e .e) .e)) (.n 0x9105d9c2e40606 (.n 0x9105d9c2c40607 (.n 0x9105d9c284c78c .e .e) .e) (.n 0x9105d9c2e40608 .e .e))) (.n 0x9105d9c365c80c (.n 0x9105d9c3040604 (.n 0x9105d9c2e5098c (.n 0x9105d9c2e4c80c .e .e) .e) (.n 0x9105d9c325c80c .e .e)) (.n 0x9105d9f2840608 (.n 0x9105d9f2840606 (.n 0x9105d9e2840607 .e .e) .e) (.n 0x9105d9f284060b .e .e)))))
private def dead_7_c7 : BST :=
  (.n 0x9105da4384c604 (.n 0x9105da42030584 (.n 0x9105da13e5080c (.n 0x9105d9f385098c (.n 0x9105d9f325080c (.n 0x9105d9f2e40607 .e .e) .e) (.n 0x9105da1385c80c (.n 0x9105da02840604 .e .e) .e)) (.n 0x9105da42030383 (.n 0x9105da42030304 (.n 0x9105da33e5080c .e .e) .e) (.n 0x9105da42030404 .e .e))) (.n 0x9105da42630384 (.n 0x9105da42630201 (.n 0x9105da42230384 (.n 0x9105da4203c607 .e .e) .e) (.n 0x9105da42630202 .e .e)) (.n 0x9105da42e40607 (.n 0x9105da4284c604 (.n 0x9105da42640604 .e .e) .e) (.n 0x9105da43240604 .e .e)))) (.n 0x9105da74840607 (.n 0x9105da72030384 (.n 0x9105da72030381 (.n 0x9105da44240604 (.n 0x9105da43e40607 .e .e) .e) (.n 0x9105da72030382 .e .e)) (.n 0x9105da73840607 (.n 0x9105da72e40607 (.n 0x9105da72840607 .e .e) .e) (.n 0x9105da73e40607 .e .e))) (.n 0x9105daf3e5080c (.n 0x9105dac4e40607 (.n 0x9105dac484c604 (.n 0x9105da94840604 .e .e) .e) (.n 0x9105daf385c80c .e .e)) (.n 0x9105db03e50607 (.n 0x9105db0385c607 (.n 0x9105daf4840604 .e .e) .e) (.n 0x9105db04830384 .e .e)))))
private def dead_7_c8 : BST :=
  (.n 0x9105f1c2830404 (.n 0x9105dba3850604 (.n 0x9105db74840604 (.n 0x9105db44e40607 (.n 0x9105db4484c604 (.n 0x9105db4484060b .e .e) .e) (.n 0x9105db73e5080c (.n 0x9105db7385c80c .e .e) .e)) (.n 0x9105db83e50607 (.n 0x9105db8385c607 (.n 0x9105db8385060b .e .e) .e) (.n 0x9105db84830384 .e .e))) (.n 0x9105ebb3e5080c (.n 0x9105eb83850604 (.n 0x9105eb44840604 (.n 0x9105e1c2840604 .e .e) .e) (.n 0x9105ebb385c80c .e .e)) (.n 0x9105f1c2830383 (.n 0x9105f1c2830304 (.n 0x9105ebb4840604 .e .e) .e) (.n 0x9105f1c2830384 .e .e)))) (.n 0x9105f1f2830382 (.n 0x9105f1c2e30384 (.n 0x9105f1c284c604 (.n 0x9105f1c283c607 (.n 0x9105f1c2830584 .e .e) .e) (.n 0x9105f1c2e30382 (.n 0x9105f1c2e30381 .e .e) .e)) (.n 0x9105f1c3250604 (.n 0x9105f1c2e50607 (.n 0x9105f1c2e40607 .e .e) .e) (.n 0x9105f1f2830381 .e .e))) (.n 0x9105f24181c201 (.n 0x9105f1f3850607 (.n 0x9105f1f2840607 (.n 0x9105f1f2830384 .e .e) .e) (.n 0x9105f213850604 .e .e)) (.n 0x9105f242830384 (.n 0x9105f242030384 (.n 0x9105f24181c202 .e .e) .e) (.n 0x9105f243830384 .e .e)))))
private def dead_7_c9 : BST :=
  (.n 0x91060343850604 (.n 0x9105f344830384 (.n 0x9105f304830384 (.n 0x9105f2f3850604 (.n 0x9105f2c4830384 (.n 0x9105f2c3e50607 .e .e) .e) (.n 0x9105f303e50607 (.n 0x9105f30385c607 .e .e) .e)) (.n 0x9105f34385c607 (.n 0x9105f34385060b (.n 0x9105f333850604 .e .e) .e) (.n 0x9105f343e50607 .e .e))) (.n 0x9105f3a3850604 (.n 0x9105f383e50607 (.n 0x9105f38385c607 (.n 0x9105f373850604 .e .e) .e) (.n 0x9105f384830384 .e .e)) (.n 0x9105f3b4830384 (.n 0x9105f3b3e50607 (.n 0x9105f3b385c607 .e .e) .e) (.n 0x9105f3d3850604 .e .e)))) (.n 0x910da2c4840607 (.n 0x9109a30385060b (.n 0x910603e3850604 (.n 0x910603b3850604 (.n 0x91060383850604 .e .e) .e) (.n 0x9109a2c4e40607 (.n 0x9109a2c484060b .e .e) .e)) (.n 0x9109a304830384 (.n 0x9109a303e50607 (.n 0x9109a30385c607 .e .e) .e) (.n 0x910da2c385098c .e .e))) (.n 0x9111a2c385090c (.n 0x910dc2c3850607 (.n 0x910da303850607 (.n 0x910da2f385080c .e .e) .e) (.n 0x910dd9c2840607 .e .e)) (.n 0x9111a2c4840606 (.n 0x9111a2c405080c (.n 0x9111a2c386080c .e .e) .e) (.n 0x9111a2c4840608 .e .e)))))
private def dead_7_c10 : BST :=
  (.n 0x9111a304830381 (.n 0x9111a303850608 (.n 0x9111a2c4e40607 (.n 0x9111a2c486480c (.n 0x9111a2c484c80c (.n 0x9111a2c4840687 .e .e) .e) (.n 0x9111a2c4a40607 (.n 0x9111a2c488480c .e .e) .e)) (.n 0x9111a2f589080c (.n 0x9111a2e385080c (.n 0x9111a2c529080c .e .e) .e) (.n 0x9111a303850606 .e .e))) (.n 0x9111a30385c607 (.n 0x9111a30385098c (.n 0x9111a303850687 (.n 0x9111a30385060b .e .e) .e) (.n 0x9111a303854607 .e .e)) (.n 0x9111a303e50607 (.n 0x9111a303a50607 (.n 0x9111a303864a0c .e .e) .e) (.n 0x9111a304270a0c .e .e)))) (.n 0x9111bb46070a0c (.n 0x9111a305890607 (.n 0x9111a304840607 (.n 0x9111a304830384 (.n 0x9111a304830382 .e .e) .e) (.n 0x9111a304870607 (.n 0x9111a304850607 .e .e) .e)) (.n 0x9111b2c385080c (.n 0x9111a336070a0c (.n 0x9111a305e70a0c .e .e) .e) (.n 0x9111bb4589080c .e .e))) (.n 0x9111c2c385c607 (.n 0x9111c2c385060b (.n 0x9111c2c3850608 (.n 0x9111c2c3850606 .e .e) .e) (.n 0x9111c2c385098c .e .e)) (.n 0x9111c2c4270a0c (.n 0x9111c2c3e50607 (.n 0x9111c2c3864a0c .e .e) .e) (.n 0x9111c2c4830381 .e .e)))))
private def dead_7_c11 : BST :=
  (.n 0x9111da42840607 (.n 0x9111d9c2840608 (.n 0x9111c303850607 (.n 0x9111c2c4850607 (.n 0x9111c2c4840607 (.n 0x9111c2c4830384 .e .e) .e) (.n 0x9111c2f5870a0c (.n 0x9111c2c4870607 .e .e) .e)) (.n 0x9111d385870a0c (.n 0x9111c375870a0c (.n 0x9111c345890607 .e .e) .e) (.n 0x9111d9c2840606 .e .e))) (.n 0x9111d9f2840607 (.n 0x9111d9c2e40607 (.n 0x9111d9c284c80c (.n 0x9111d9c284060b .e .e) .e) (.n 0x9111d9c325080c .e .e)) (.n 0x9111da42030382 (.n 0x9111da42030381 (.n 0x9111da1385080c .e .e) .e) (.n 0x9111da42030384 .e .e)))) (.n 0x9111f1c2830382 (.n 0x9111db44840607 (.n 0x9111daf385080c (.n 0x9111dac4840607 (.n 0x9111da43840607 .e .e) .e) (.n 0x9111db03850607 .e .e)) (.n 0x9111ebb385080c (.n 0x9111db83850607 (.n 0x9111db7385080c .e .e) .e) (.n 0x9111f1c2830381 .e .e))) (.n 0x9111f343850607 (.n 0x9111f2c3850607 (.n 0x9111f1c2840607 (.n 0x9111f1c2830384 .e .e) .e) (.n 0x9111f303850607 .e .e)) (.n 0x91120b4589098c (.n 0x9111f3b3850607 (.n 0x9111f383850607 .e .e) .e) (.n 0x91120b45e9080c .e .e)))))
private def dead_7_c12 : BST :=
  (.n 0x9115a2c4840304 (.n 0x9115a2c385098b (.n 0x91120be3850607 (.n 0x91120b85e70a0c (.n 0x91120b85890607 (.n 0x91120b46670a0c .e .e) .e) (.n 0x91120bb4840607 (.n 0x91120bb385098c .e .e) .e)) (.n 0x9115a2c3850983 (.n 0x9115a2c3850904 (.n 0x9115a2c385080a .e .e) .e) (.n 0x9115a2c3850985 .e .e))) (.n 0x9115a2c3864b90 (.n 0x9115a2c385ca13 (.n 0x9115a2c3858807 (.n 0x9115a2c385098f .e .e) .e) (.n 0x9115a2c3860804 .e .e)) (.n 0x9115a2c4050804 (.n 0x9115a2c3e70a13 (.n 0x9115a2c3c50807 .e .e) .e) (.n 0x9115a2c427ca10 .e .e)))) (.n 0x9115a2c4850984 (.n 0x9115a2c484c201 (.n 0x9115a2c4840587 (.n 0x9115a2c4840385 (.n 0x9115a2c4840383 .e .e) .e) (.n 0x9115a2c4840787 (.n 0x9115a2c484060b .e .e) .e)) (.n 0x9115a2c484c604 (.n 0x9115a2c484c384 (.n 0x9115a2c484c202 .e .e) .e) (.n 0x9115a2c484c804 .e .e))) (.n 0x9115a2c4884804 (.n 0x9115a2c4870984 (.n 0x9115a2c4864804 (.n 0x9115a2c485c807 .e .e) .e) (.n 0x9115a2c487c807 .e .e)) (.n 0x9115a2c5290804 (.n 0x9115a2c4e90807 (.n 0x9115a2c4e40607 .e .e) .e) (.n 0x9115a2e3850804 .e .e)))))
private def dead_7_c13 : BST :=
  (.n 0x9115a30385c607 (.n 0x9115a2f4850804 (.n 0x9115a2f3e70a10 (.n 0x9115a2f385080f (.n 0x9115a2f385080b (.n 0x9115a2f3850805 .e .e) .e) (.n 0x9115a2f385ca10 (.n 0x9115a2f3850984 .e .e) .e)) (.n 0x9115a2f4840384 (.n 0x9115a2f4840202 (.n 0x9115a2f4840201 .e .e) .e) (.n 0x9115a2f4840604 .e .e))) (.n 0x9115a303850385 (.n 0x9115a303850304 (.n 0x9115a2f5890804 (.n 0x9115a2f4870804 .e .e) .e) (.n 0x9115a303850383 .e .e)) (.n 0x9115a303850787 (.n 0x9115a30385060b (.n 0x9115a303850587 .e .e) .e) (.n 0x9115a303850984 .e .e)))) (.n 0x9115a304850384 (.n 0x9115a304270a04 (.n 0x9115a303e50607 (.n 0x9115a303864a04 (.n 0x9115a30385ca07 .e .e) .e) (.n 0x9115a303e70a07 .e .e)) (.n 0x9115a304830384 (.n 0x9115a30481c202 (.n 0x9115a30481c201 .e .e) .e) (.n 0x9115a304840384 .e .e))) (.n 0x9115a333850202 (.n 0x9115a305e70a04 (.n 0x9115a305890384 (.n 0x9115a304870384 .e .e) .e) (.n 0x9115a333850201 .e .e)) (.n 0x9115a333850804 (.n 0x9115a333850604 (.n 0x9115a333850384 .e .e) .e) (.n 0x9115a333850984 .e .e)))))
private def dead_7_c14 : BST :=
  (.n 0x9115c2c4870384 (.n 0x9115c2c385ca07 (.n 0x9115c2c3850304 (.n 0x9115b2c3850804 (.n 0x9115a336070a04 (.n 0x9115a335e70a04 .e .e) .e) (.n 0x9115bb46070a04 (.n 0x9115bb45890804 .e .e) .e)) (.n 0x9115c2c3850984 (.n 0x9115c2c3850787 (.n 0x9115c2c3850383 .e .e) .e) (.n 0x9115c2c385c607 .e .e))) (.n 0x9115c2c481c201 (.n 0x9115c2c3e70a07 (.n 0x9115c2c3e50607 (.n 0x9115c2c3864a04 .e .e) .e) (.n 0x9115c2c4270a04 .e .e)) (.n 0x9115c2c4840384 (.n 0x9115c2c4830384 (.n 0x9115c2c481c202 .e .e) .e) (.n 0x9115c2c4850384 .e .e)))) (.n 0x9115d345870a04 (.n 0x9115c2f5870a04 (.n 0x9115c2f3850384 (.n 0x9115c2f3850202 (.n 0x9115c2f3850201 .e .e) .e) (.n 0x9115c2f3850804 (.n 0x9115c2f3850604 .e .e) .e)) (.n 0x9115c345e70a04 (.n 0x9115c345890384 (.n 0x9115c303850384 .e .e) .e) (.n 0x9115c375870a04 .e .e))) (.n 0x9115d9c284c201 (.n 0x9115d9c2840383 (.n 0x9115d9c2840304 (.n 0x9115d385870a04 .e .e) .e) (.n 0x9115d9c2840787 .e .e)) (.n 0x9115d9c284c604 (.n 0x9115d9c284c384 (.n 0x9115d9c284c202 .e .e) .e) (.n 0x9115d9c284c804 .e .e)))))
private def dead_7_c15 : BST :=
  (.n 0x9115f1c281c201 (.n 0x9115dac3850984 (.n 0x9115da4201c201 (.n 0x9115d9f2840607 (.n 0x9115d9c3250804 (.n 0x9115d9c2e50807 .e .e) .e) (.n 0x9115da13850804 (.n 0x9115d9f3850807 .e .e) .e)) (.n 0x9115da42840384 (.n 0x9115da42030384 (.n 0x9115da4201c202 .e .e) .e) (.n 0x9115da43840384 .e .e))) (.n 0x9115db44840384 (.n 0x9115db03850384 (.n 0x9115daf3850804 (.n 0x9115dac4840384 .e .e) .e) (.n 0x9115db43850984 .e .e)) (.n 0x9115eb43850804 (.n 0x9115db83850384 (.n 0x9115db73850804 .e .e) .e) (.n 0x9115ebb3850804 .e .e)))) (.n 0x91160b45e90804 (.n 0x9115f303850384 (.n 0x9115f1c2840384 (.n 0x9115f1c2830384 (.n 0x9115f1c281c202 .e .e) .e) (.n 0x9115f2c3850384 .e .e)) (.n 0x9115f3b3850384 (.n 0x9115f383850384 (.n 0x9115f343850384 .e .e) .e) (.n 0x91160b45890984 .e .e))) (.n 0x91160bb3850984 (.n 0x91160b85890384 (.n 0x91160b46670a04 (.n 0x91160b46090384 .e .e) .e) (.n 0x91160b85e70a04 .e .e)) (.n 0x91162345870a13 (.n 0x91160be3850384 (.n 0x91160bb4840384 .e .e) .e) (.n 0x91162345890807 .e .e)))))
private def dead_7_c16 : BST :=
  (.n 0x9305a303e50607 (.n 0x911e2b45e70a10 (.n 0x911da303850607 (.n 0x911623b3850807 (.n 0x91162385870a07 (.n 0x91162346070a07 .e .e) .e) (.n 0x911da2c4840607 (.n 0x9119a2c3850807 .e .e) .e)) (.n 0x911e2b45870a13 (.n 0x911dd9c2840607 (.n 0x911dc2c3850607 .e .e) .e) (.n 0x911e2b45890807 .e .e))) (.n 0x9305a2c484c604 (.n 0x911e2bb3850807 (.n 0x911e2b85870a07 (.n 0x911e2b46070a07 .e .e) .e) (.n 0x9305a2c484060b .e .e)) (.n 0x9305a30385060b (.n 0x9305a2f4840604 (.n 0x9305a2c4e40607 .e .e) .e) (.n 0x9305a30385c607 .e .e)))) (.n 0x97220b45e9080c (.n 0x9505a303850607 (.n 0x9505a2c385098c (.n 0x9305a333850604 (.n 0x9305a304830384 .e .e) .e) (.n 0x9505a2f385080c (.n 0x9505a2c4840607 .e .e) .e)) (.n 0x9515a2c3850807 (.n 0x9505d9c2840607 (.n 0x9505c2c3850607 .e .e) .e) (.n 0x97220b4589098c .e .e))) (.n 0x97220bb385098c (.n 0x97220b85890607 (.n 0x97220b46670a0c (.n 0x97220b46090607 .e .e) .e) (.n 0x97220b85e70a0c .e .e)) (.n 0x97222b45870a13 (.n 0x97220be3850607 (.n 0x97220bb4840607 .e .e) .e) (.n 0x97222b45890807 .e .e)))))
private def dead_7_c17 : BST :=
  (.n 0x9b05a2c484078c (.n 0x9915a2c3850804 (.n 0x9905a2c4840604 (.n 0x97222bb3850807 (.n 0x97222b85870a07 (.n 0x97222b46070a07 .e .e) .e) (.n 0x9905a2c3e5080c (.n 0x9905a2c385c80c .e .e) .e)) (.n 0x9905d9c2840604 (.n 0x9905c2c3850604 (.n 0x9905a303850604 .e .e) .e) (.n 0x9911a2c385080c .e .e))) (.n 0x9b05a2c3e5480c (.n 0x9b05a2c3a5c80c (.n 0x9b05a2c385880c (.n 0x9b05a2c385080e .e .e) .e) (.n 0x9b05a2c3c5080c .e .e)) (.n 0x9b05a2c4840605 (.n 0x9b05a2c4840603 (.n 0x9b05a2c3e5c80c .e .e) .e) (.n 0x9b05a2c484060b .e .e)))) (.n 0x9b05a2c4e5c80c (.n 0x9b05a2c4e40601 (.n 0x9b05a2c485c80c (.n 0x9b05a2c484c604 (.n 0x9b05a2c4844604 .e .e) .e) (.n 0x9b05a2c4a40604 (.n 0x9b05a2c487c80c .e .e) .e)) (.n 0x9b05a2c4e40607 (.n 0x9b05a2c4e40604 (.n 0x9b05a2c4e40602 .e .e) .e) (.n 0x9b05a2c4e5080c .e .e))) (.n 0x9b05a2f4840604 (.n 0x9b05a2c4e9080c (.n 0x9b05a2c4e7c80c (.n 0x9b05a2c4e7080c .e .e) .e) (.n 0x9b05a2d4840604 .e .e)) (.n 0x9b05a30385060b (.n 0x9b05a303850605 (.n 0x9b05a303850603 .e .e) .e) (.n 0x9b05a30385078c .e .e)))))
private def dead_7_c18 : BST :=
  (.n 0x9b05a30587ca0c (.n 0x9b05a303e50607 (.n 0x9b05a30385ca0c (.n 0x9b05a30385c604 (.n 0x9b05a30385c602 (.n 0x9b05a30385c601 .e .e) .e) (.n 0x9b05a30385c80c (.n 0x9b05a30385c607 .e .e) .e)) (.n 0x9b05a303e50602 (.n 0x9b05a303e50601 (.n 0x9b05a303a50604 .e .e) .e) (.n 0x9b05a303e50604 .e .e))) (.n 0x9b05a304830384 (.n 0x9b05a304830201 (.n 0x9b05a303e70a0c (.n 0x9b05a303e5080c .e .e) .e) (.n 0x9b05a304830202 .e .e)) (.n 0x9b05a304870604 (.n 0x9b05a304850604 (.n 0x9b05a304840604 .e .e) .e) (.n 0x9b05a305870b8c .e .e)))) (.n 0x9b05f343850604 (.n 0x9b05c345890604 (.n 0x9b05a333850604 (.n 0x9b05a313850604 (.n 0x9b05a305890604 .e .e) .e) (.n 0x9b05c34587ca0c (.n 0x9b05c345870b8c .e .e) .e)) (.n 0x9b05db44840604 (.n 0x9b05db43e5080c (.n 0x9b05db4385c80c .e .e) .e) (.n 0x9b05db83850604 .e .e))) (.n 0x9b15a2c3850805 (.n 0x9b120b46070a0c (.n 0x9b120b4589080c (.n 0x9b0da2c385080c .e .e) .e) (.n 0x9b15a2c3850803 .e .e)) (.n 0x9b15a2c3850984 (.n 0x9b15a2c385080f (.n 0x9b15a2c385080b .e .e) .e) (.n 0x9b15a2c385c80c .e .e)))))
private def dead_7_c19 : BST :=
  (.n 0x9b1e2b45870a10 (.n 0x9b15a303850202 (.n 0x9b15a2c4840604 (.n 0x9b15a2c4840201 (.n 0x9b15a2c3e70a10 (.n 0x9b15a2c3e5080c .e .e) .e) (.n 0x9b15a2c4840384 (.n 0x9b15a2c4840202 .e .e) .e)) (.n 0x9b15a2f3850804 (.n 0x9b15a2c4870804 (.n 0x9b15a2c4850804 .e .e) .e) (.n 0x9b15a303850201 .e .e))) (.n 0x9b15c345870a04 (.n 0x9b15a303850804 (.n 0x9b15a303850604 (.n 0x9b15a303850384 .e .e) .e) (.n 0x9b15a305870a04 .e .e)) (.n 0x9b160b46070a04 (.n 0x9b160b45890804 (.n 0x9b15db43850804 .e .e) .e) (.n 0x9b162345870a10 .e .e)))) (.n 0x9b220bb4840604 (.n 0x9b220b85870b8c (.n 0x9b220b4607ca0c (.n 0x9b220b46070b8c (.n 0x9b220b4589c80c .e .e) .e) (.n 0x9b220b46090604 .e .e)) (.n 0x9b220bb385c80c (.n 0x9b220b85890604 (.n 0x9b220b8587ca0c .e .e) .e) (.n 0x9b220bb3e5080c .e .e))) (.n 0x9b2223b385080c (.n 0x9b222346070a0c (.n 0x9b22234589080c (.n 0x9b220be3850604 .e .e) .e) (.n 0x9b222385870a0c .e .e)) (.n 0x9b222b85870a04 (.n 0x9b222b46070a04 (.n 0x9b222b45890804 .e .e) .e) (.n 0x9b222bb3850804 .e .e)))))
private def dead_7_c20 : BST :=
  (.n 0xa105a2c3e4060b (.n 0xa105a2c3840609 (.n 0x9f220b4589080c (.n 0x9b2e0bb385080c (.n 0x9b2e0b85870a0c (.n 0x9b2e0b46070a0c .e .e) .e) (.n 0x9d05a2c385080c (.n 0x9b2e2b45870a10 .e .e) .e)) (.n 0x9f360b46070a0c (.n 0x9f360b4589080c (.n 0x9f220b46070a0c .e .e) .e) (.n 0x9f362b45870a10 .e .e))) (.n 0xa105a2c386c80c (.n 0xa105a2c3848604 (.n 0xa105a2c3840707 (.n 0xa105a2c384060a .e .e) .e) (.n 0xa105a2c385c98c .e .e)) (.n 0xa105a2c3e40606 (.n 0xa105a2c3c40607 (.n 0xa105a2c3a4060b .e .e) .e) (.n 0xa105a2c3e40608 .e .e)))) (.n 0xa105a2f385c80c (.n 0xa105a2c467c80c (.n 0xa105a2c4040604 (.n 0xa105a2c3e6480c (.n 0xa105a2c3e4c80c .e .e) .e) (.n 0xa105a2c467080c (.n 0xa105a2c427c80c .e .e) .e)) (.n 0xa105a2c4e40607 (.n 0xa105a2c484c604 (.n 0xa105a2c484060b .e .e) .e) (.n 0xa105a2e3840604 .e .e))) (.n 0xa105a303830385 (.n 0xa105a303830304 (.n 0xa105a2f587c80c (.n 0xa105a2f4840604 .e .e) .e) (.n 0xa105a303830383 .e .e)) (.n 0xa105a303830582 (.n 0xa105a303830581 (.n 0xa105a303830404 .e .e) .e) (.n 0xa105a303830584 .e .e)))))
private def dead_7_c21 : BST :=
  (.n 0xa105b2c3840604 (.n 0xa105a303e40607 (.n 0xa105a303864604 (.n 0xa105a30384c604 (.n 0xa105a30384060b (.n 0xa105a30383c607 .e .e) .e) (.n 0xa105a30385c607 (.n 0xa105a30385060b .e .e) .e)) (.n 0xa105a303e30382 (.n 0xa105a303e30381 (.n 0xa105a303a30384 .e .e) .e) (.n 0xa105a303e30384 .e .e))) (.n 0xa105a30587060b (.n 0xa105a304270604 (.n 0xa105a303e70607 (.n 0xa105a303e50607 .e .e) .e) (.n 0xa105a304830384 .e .e)) (.n 0xa105a333850604 (.n 0xa105a305e70604 (.n 0xa105a30587c607 .e .e) .e) (.n 0xa105a336070604 .e .e)))) (.n 0xa105c2c3864604 (.n 0xa105c2c3830404 (.n 0xa105c2c3830304 (.n 0xa105bb46070604 (.n 0xa105bb4587c80c .e .e) .e) (.n 0xa105c2c3830383 .e .e)) (.n 0xa105c2c384c604 (.n 0xa105c2c383c607 (.n 0xa105c2c3830584 .e .e) .e) (.n 0xa105c2c385c607 .e .e))) (.n 0xa105c2c3e50607 (.n 0xa105c2c3e30384 (.n 0xa105c2c3e30382 (.n 0xa105c2c3e30381 .e .e) .e) (.n 0xa105c2c3e40607 .e .e)) (.n 0xa105c2c4830384 (.n 0xa105c2c4270604 (.n 0xa105c2c3e70607 .e .e) .e) (.n 0xa105c2f3850604 .e .e)))))
private def dead_7_c22 : BST :=
  (.n 0xa105da42030384 (.n 0xa105d9c2640604 (.n 0xa105d9c2030304 (.n 0xa105c34587c607 (.n 0xa105c34587060b (.n 0xa105c303830384 .e .e) .e) (.n 0xa105d385870604 (.n 0xa105c375870604 .e .e) .e)) (.n 0xa105d9c2030584 (.n 0xa105d9c2030404 (.n 0xa105d9c2030383 .e .e) .e) (.n 0xa105d9c203c607 .e .e))) (.n 0xa105d9f2030382 (.n 0xa105d9c3240604 (.n 0xa105d9c2e40607 (.n 0xa105d9c284c604 .e .e) .e) (.n 0xa105d9f2030381 .e .e)) (.n 0xa105d9f3840607 (.n 0xa105d9f2840607 (.n 0xa105d9f2030384 .e .e) .e) (.n 0xa105da13840604 .e .e)))) (.n 0xa105f1c2030384 (.n 0xa105db73840604 (.n 0xa105db03830384 (.n 0xa105daf3840604 (.n 0xa105dac3e40607 .e .e) .e) (.n 0xa105db43e40607 (.n 0xa105db4384060b .e .e) .e)) (.n 0xa105f1c181c201 (.n 0xa105ebb3840604 (.n 0xa105db83830384 .e .e) .e) (.n 0xa105f1c181c202 .e .e))) (.n 0xa105f383830384 (.n 0xa105f303830384 (.n 0xa105f2c3830384 (.n 0xa105f1c2830384 .e .e) .e) (.n 0xa105f343830384 .e .e)) (.n 0xa1120b46070607 (.n 0xa10da2c3840607 (.n 0xa105f3b3830384 .e .e) .e) (.n 0xa1120b85870607 .e .e)))))
private def dead_7_c23 : BST :=
  (.n 0xa115a303850384 (.n 0xa115a2c3e40607 (.n 0xa115a2c3840787 (.n 0xa115a2c3840385 (.n 0xa115a2c3840383 (.n 0xa115a2c3840304 .e .e) .e) (.n 0xa115a2c384060b (.n 0xa115a2c3840587 .e .e) .e)) (.n 0xa115a2c385c807 (.n 0xa115a2c3850984 (.n 0xa115a2c384c804 .e .e) .e) (.n 0xa115a2c3864804 .e .e))) (.n 0xa115a2f5870804 (.n 0xa115a2c4840384 (.n 0xa115a2c4270804 (.n 0xa115a2c3e70807 .e .e) .e) (.n 0xa115a2f3850804 .e .e)) (.n 0xa115a303830384 (.n 0xa115a30381c202 (.n 0xa115a30381c201 .e .e) .e) (.n 0xa115a303840384 .e .e)))) (.n 0xa115d9c201c202 (.n 0xa115c2c3830384 (.n 0xa115c2c381c201 (.n 0xa115bb45870804 (.n 0xa115a305870384 .e .e) .e) (.n 0xa115c2c381c202 .e .e)) (.n 0xa115c345870384 (.n 0xa115c2c3850384 (.n 0xa115c2c3840384 .e .e) .e) (.n 0xa115d9c201c201 .e .e))) (.n 0xa1160b46070384 (.n 0xa115dac3840384 (.n 0xa115d9c2840384 (.n 0xa115d9c2030384 .e .e) .e) (.n 0xa115db43840384 .e .e)) (.n 0xa1162345870807 (.n 0xa1160bb3840384 (.n 0xa1160b85870384 .e .e) .e) (.n 0xa11e2b45870807 .e .e)))))
private def dead_7_c24 : BST :=
  (.n 0xa13e0b4587080c (.n 0xa12e0b46070607 (.n 0xa1222385870607 (.n 0xa1220bb3e40607 (.n 0xa1220b8587c607 (.n 0xa1220b4607c607 .e .e) .e) (.n 0xa1222346070607 (.n 0xa1220be3830384 .e .e) .e)) (.n 0xa1222b85870384 (.n 0xa1222b46070384 (.n 0xa12223b3840607 .e .e) .e) (.n 0xa1222bb3840384 .e .e))) (.n 0xa1360b46070604 (.n 0xa12e2b45870807 (.n 0xa12e0bb3840607 (.n 0xa12e0b85870607 .e .e) .e) (.n 0xa1360b4587c80c .e .e)) (.n 0xa136234587080c (.n 0xa1360bb3840604 (.n 0xa1360b85870604 .e .e) .e) (.n 0xa1362b45870804 .e .e)))) (.n 0xa905a2c385c80c (.n 0xa5420b46070607 (.n 0xa5220b85870607 (.n 0xa5220b46070607 (.n 0xa305a2c3840607 .e .e) .e) (.n 0xa5360b4587080c (.n 0xa5220bb3840607 .e .e) .e)) (.n 0xa5422b45870807 (.n 0xa5420bb3840607 (.n 0xa5420b85870607 .e .e) .e) (.n 0xa705a2c3840604 .e .e))) (.n 0xa9420b4587c80c (.n 0xa905a303850604 (.n 0xa905a2c4840604 (.n 0xa905a2c3e5080c .e .e) .e) (.n 0xa915a2c3850804 .e .e)) (.n 0xa9420bb3840604 (.n 0xa9420b85870604 (.n 0xa9420b46070604 .e .e) .e) (.n 0xa9422b45870804 .e .e)))))
private def dead_7_c25 : BST :=
  (.n 0xad05a2c4e40607 (.n 0xad05a2c2e4c80c (.n 0xad05a2c2a4060b (.n 0xad05a2c284060a (.n 0xad05a2c2840609 (.n 0xab420b4587080c .e .e) .e) (.n 0xad05a2c2848604 (.n 0xad05a2c2840707 .e .e) .e)) (.n 0xad05a2c2e40608 (.n 0xad05a2c2e40606 (.n 0xad05a2c2c40607 .e .e) .e) (.n 0xad05a2c2e4060b .e .e))) (.n 0xad05a2c3e5098c (.n 0xad05a2c365080c (.n 0xad05a2c325c80c (.n 0xad05a2c3040604 .e .e) .e) (.n 0xad05a2c365c80c .e .e)) (.n 0xad05a2c484060b (.n 0xad05a2c465080c (.n 0xad05a2c425c80c .e .e) .e) (.n 0xad05a2c484c604 .e .e)))) (.n 0xad05a302830582 (.n 0xad05a302830304 (.n 0xad05a2f4840604 (.n 0xad05a2f3e5080c (.n 0xad05a2e2840604 .e .e) .e) (.n 0xad05a2f585c80c .e .e)) (.n 0xad05a302830404 (.n 0xad05a302830385 (.n 0xad05a302830383 .e .e) .e) (.n 0xad05a302830581 .e .e))) (.n 0xad05a30284c604 (.n 0xad05a30283c607 (.n 0xad05a302830587 (.n 0xad05a302830584 .e .e) .e) (.n 0xad05a30284060b .e .e)) (.n 0xad05a302e30382 (.n 0xad05a302e30381 (.n 0xad05a302a30384 .e .e) .e) (.n 0xad05a302e30384 .e .e)))))
private def dead_7_c26 : BST :=
  (.n 0xad05c2c284c604 (.n 0xad05a333850604 (.n 0xad05a304250604 (.n 0xad05a30385060b (.n 0xad05a303250604 (.n 0xad05a302e50607 .e .e) .e) (.n 0xad05a303e50607 (.n 0xad05a30385c607 .e .e) .e)) (.n 0xad05a30585c607 (.n 0xad05a30585060b (.n 0xad05a304830384 .e .e) .e) (.n 0xad05a305e50604 .e .e))) (.n 0xad05c2c2830304 (.n 0xad05bb4585c80c (.n 0xad05b2c2840604 (.n 0xad05a336050604 .e .e) .e) (.n 0xad05bb46050604 .e .e)) (.n 0xad05c2c2830584 (.n 0xad05c2c2830404 (.n 0xad05c2c2830383 .e .e) .e) (.n 0xad05c2c283c607 .e .e)))) (.n 0xad05c2f3850604 (.n 0xad05c2c3250604 (.n 0xad05c2c2e30384 (.n 0xad05c2c2e30382 (.n 0xad05c2c2e30381 .e .e) .e) (.n 0xad05c2c2e50607 (.n 0xad05c2c2e40607 .e .e) .e)) (.n 0xad05c2c4250604 (.n 0xad05c2c3e50607 (.n 0xad05c2c385c607 .e .e) .e) (.n 0xad05c2c4830384 .e .e))) (.n 0xad05c375850604 (.n 0xad05c34585060b (.n 0xad05c302830384 (.n 0xad05c2f5850604 .e .e) .e) (.n 0xad05c34585c607 .e .e)) (.n 0xad05d942030383 (.n 0xad05d942030304 (.n 0xad05d385850604 .e .e) .e) (.n 0xad05d942030404 .e .e)))))
private def dead_7_c27 : BST :=
  (.n 0xad05f14181c201 (.n 0xad05da12840604 (.n 0xad05d972840607 (.n 0xad05d972030381 (.n 0xad05d942640604 (.n 0xad05d94203c607 .e .e) .e) (.n 0xad05d972030384 (.n 0xad05d972030382 .e .e) .e)) (.n 0xad05d9c2e40607 (.n 0xad05d9c284c604 (.n 0xad05d992840604 .e .e) .e) (.n 0xad05d9f2840607 .e .e))) (.n 0xad05db4284060b (.n 0xad05daf2840604 (.n 0xad05dac2e40607 (.n 0xad05da42030384 .e .e) .e) (.n 0xad05db02830384 .e .e)) (.n 0xad05db82830384 (.n 0xad05db72840604 (.n 0xad05db42e40607 .e .e) .e) (.n 0xad05ebb2840604 .e .e)))) (.n 0xad120b46050607 (.n 0xad05f302830384 (.n 0xad05f1c2830384 (.n 0xad05f142030384 (.n 0xad05f14181c202 .e .e) .e) (.n 0xad05f2c2830384 .e .e)) (.n 0xad05f3b2830384 (.n 0xad05f382830384 (.n 0xad05f342830384 .e .e) .e) (.n 0xad0da2c2840607 .e .e))) (.n 0xad15a2c2840385 (.n 0xad15a2c2840304 (.n 0xad120bb2840607 (.n 0xad120b85850607 .e .e) .e) (.n 0xad15a2c2840383 .e .e)) (.n 0xad15a2c2840787 (.n 0xad15a2c284060b (.n 0xad15a2c2840587 .e .e) .e) (.n 0xad15a2c284c804 .e .e)))))
private def dead_7_c28 : BST :=
  (.n 0xad15c345850384 (.n 0xad15a302830384 (.n 0xad15a2c4840384 (.n 0xad15a2c3850984 (.n 0xad15a2c3250804 (.n 0xad15a2c2e50807 .e .e) .e) (.n 0xad15a2c4250804 (.n 0xad15a2c3e50807 .e .e) .e)) (.n 0xad15a30281c201 (.n 0xad15a2f5850804 (.n 0xad15a2f3850804 .e .e) .e) (.n 0xad15a30281c202 .e .e))) (.n 0xad15c2c281c201 (.n 0xad15a305850384 (.n 0xad15a303850384 (.n 0xad15a302840384 .e .e) .e) (.n 0xad15bb45850804 .e .e)) (.n 0xad15c2c2840384 (.n 0xad15c2c2830384 (.n 0xad15c2c281c202 .e .e) .e) (.n 0xad15c2c3850384 .e .e)))) (.n 0xad1e2b45850807 (.n 0xad15db42840384 (.n 0xad15d942030384 (.n 0xad15d94201c202 (.n 0xad15d94201c201 .e .e) .e) (.n 0xad15dac2840384 (.n 0xad15d9c2840384 .e .e) .e)) (.n 0xad160bb2840384 (.n 0xad160b85850384 (.n 0xad160b46050384 .e .e) .e) (.n 0xad162345850807 .e .e))) (.n 0xad220be2830384 (.n 0xad220b8585c607 (.n 0xad220b4605c607 (.n 0xad220b4605060b .e .e) .e) (.n 0xad220bb2e40607 .e .e)) (.n 0xad2223b2840607 (.n 0xad222385850607 (.n 0xad222346050607 .e .e) .e) (.n 0xad222b46050384 .e .e)))))
private def dead_7_c29 : BST :=
  (.n 0xb1220b46050607 (.n 0xad362b45850804 (.n 0xad360b4585c80c (.n 0xad2e0b85850607 (.n 0xad2e0b46050607 (.n 0xad222bb2840384 .e .e) .e) (.n 0xad2e2b45850807 (.n 0xad2e0bb2840607 .e .e) .e)) (.n 0xad360bb2840604 (.n 0xad360b85850604 (.n 0xad360b46050604 .e .e) .e) (.n 0xad36234585080c .e .e))) (.n 0xad420bb2030384 (.n 0xad420b46030384 (.n 0xad420b4584060b (.n 0xad3e0b4585080c .e .e) .e) (.n 0xad420b85830384 .e .e)) (.n 0xad4a0b45840607 (.n 0xad422b45840384 (.n 0xad422345840607 .e .e) .e) (.n 0xaf05a2c2840607 .e .e)))) (.n 0xb505a2c385c80c (.n 0xb15a0b46050607 (.n 0xb1360b4585080c (.n 0xb1220bb2840607 (.n 0xb1220b85850607 .e .e) .e) (.n 0xb1420b45840607 .e .e)) (.n 0xb15a2b45850807 (.n 0xb15a0bb2840607 (.n 0xb15a0b85850607 .e .e) .e) (.n 0xb305a2c2840604 .e .e))) (.n 0xb55a0b4585c80c (.n 0xb505a303850604 (.n 0xb505a2c4840604 (.n 0xb505a2c3e5080c .e .e) .e) (.n 0xb515a2c3850804 .e .e)) (.n 0xb55a0bb2840604 (.n 0xb55a0b85850604 (.n 0xb55a0b46050604 .e .e) .e) (.n 0xb55a2b45850804 .e .e)))))
private def dead_7_c30 : BST :=
  (.n 0xb905a2c4e40607 (.n 0xb905a2c203c607 (.n 0xb905a2c2030404 (.n 0xb905a2c2030383 (.n 0xb905a2c2030304 (.n 0xb75a0b4585080c .e .e) .e) (.n 0xb905a2c2030385 (.n 0xb905a2c2030384 .e .e) .e)) (.n 0xb905a2c2030584 (.n 0xb905a2c2030582 (.n 0xb905a2c2030581 .e .e) .e) (.n 0xb905a2c2030587 .e .e))) (.n 0xb905a2c384060b (.n 0xb905a2c2e40607 (.n 0xb905a2c284060b (.n 0xb905a2c2640604 .e .e) .e) (.n 0xb905a2c3240604 .e .e)) (.n 0xb905a2c484060b (.n 0xb905a2c4240604 (.n 0xb905a2c3e40607 .e .e) .e) (.n 0xb905a2c484c604 .e .e)))) (.n 0xb905bb45840604 (.n 0xb905a302030384 (.n 0xb905a2f5840604 (.n 0xb905a2f4840604 (.n 0xb905a2c5240604 .e .e) .e) (.n 0xb905a30181c202 (.n 0xb905a30181c201 .e .e) .e)) (.n 0xb905a304830384 (.n 0xb905a303830384 (.n 0xb905a302830384 .e .e) .e) (.n 0xb905a305830384 .e .e))) (.n 0xb905c2c3830384 (.n 0xb905c2c2030384 (.n 0xb905c2c181c202 (.n 0xb905c2c181c201 .e .e) .e) (.n 0xb905c2c2830384 .e .e)) (.n 0xb905d90181c201 (.n 0xb905c345830384 (.n 0xb905c2c4830384 .e .e) .e) (.n 0xb905d90181c202 .e .e)))))
private def dead_7_c31 : BST :=
  (.n 0xb9420b4584060b (.n 0xb915a2c4840384 (.n 0xb915a2c201c201 (.n 0xb905dac2030384 (.n 0xb905da42030384 (.n 0xb905d9c2030384 .e .e) .e) (.n 0xb9120b45840607 (.n 0xb905db42030384 .e .e) .e)) (.n 0xb915a2c2840384 (.n 0xb915a2c2030384 (.n 0xb915a2c201c202 .e .e) .e) (.n 0xb915a2c3840384 .e .e))) (.n 0xb9220bb2030384 (.n 0xb9220b46030384 (.n 0xb9220b4584060b (.n 0xb9160b45840384 .e .e) .e) (.n 0xb9220b85830384 .e .e)) (.n 0xb92e0b45840607 (.n 0xb9222b45840384 (.n 0xb9222345840607 .e .e) .e) (.n 0xb9360b45840604 .e .e)))) (.n 0xb95a0bb2030384 (.n 0xb94a0b45840607 (.n 0xb9420bb2030384 (.n 0xb9420b85830384 (.n 0xb9420b46030384 .e .e) .e) (.n 0xb9422b45840384 .e .e)) (.n 0xb95a0b46030384 (.n 0xb95a0b4584060b (.n 0xb9520b45840604 .e .e) .e) (.n 0xb95a0b85830384 .e .e))) (.n 0xbd420b45840607 (.n 0xb96a0b45840604 (.n 0xb9620b45840607 (.n 0xb95a2b45840384 .e .e) .e) (.n 0xbd220b45840607 .e .e)) (.n 0xc105a2c4840604 (.n 0xbd720b45840607 (.n 0xbd5a0b45840607 .e .e) .e) (.n 0xc1720b45840604 .e .e)))))
private def dead_7 : BST :=
  (.n 0x91162345e70a10 (.n 0x9105db33850604 (.n 0x9105a305e7ca0c (.n 0x9105a2c4e9098c (.n 0x15a0be2830384 dead_7_c0 dead_7_c1) (.n 0x9105a303e5098c dead_7_c2 dead_7_c3)) (.n 0x9105c2f4830201 (.n 0x9105c2c385c98c dead_7_c4 dead_7_c5) (.n 0x9105d9f284c80c dead_7_c6 dead_7_c7))) (.n 0x91120b46090607 (.n 0x9111a2c484060b (.n 0x9105f2c385c607 dead_7_c8 dead_7_c9) (.n 0x9111c2c4830382 dead_7_c10 dead_7_c11)) (.n 0x9115a335870a04 (.n 0x9115a2f3850803 dead_7_c12 dead_7_c13) (.n 0x9115d9c2e40607 dead_7_c14 dead_7_c15)))) (.n 0xa1220b4607060b (.n 0x9b2e0b4589080c (.n 0x9b05a303854604 (.n 0x97222b45e70a10 dead_7_c16 dead_7_c17) (.n 0x9b15a2c385ca10 dead_7_c18 dead_7_c19)) (.n 0xa105c2f5870604 (.n 0xa105a303830587 dead_7_c20 dead_7_c21) (.n 0xa1120bb3840607 dead_7_c22 dead_7_c23))) (.n 0xad15a2c2e40607 (.n 0xad05a302e40607 (.n 0xa94a0b4587080c dead_7_c24 dead_7_c25) (.n 0xad05d942030584 dead_7_c26 dead_7_c27)) (.n 0xb5620b4585080c (.n 0xad222b85850384 dead_7_c28 dead_7_c29) (.n 0xb905d942030384 dead_7_c30 dead_7_c31)))))
private def dead_8_c0 : BST :=
  (.n 0xa105a303830384 (.n 0x9105f1c2830384 (.n 0x9105a333850604 (.n 0x9105a30385060b (.n 0x9105a2c4e40607 (.n 0x9105a2c484c604 (.n 0x9105a2c484060b .e .e) .e) (.n 0x9105a2f4840604 .e .e)) (.n 0x9105a303e50607 (.n 0x9105a30385c607 .e .e) (.n 0x9105a304830384 .e .e))) (.n 0x9105d9c284c604 (.n 0x9105c2c4830384 (.n 0x9105c2c3e50607 (.n 0x9105c2c385c607 .e .e) .e) (.n 0x9105c2f3850604 .e .e)) (.n 0x9105d9f2840607 (.n 0x9105d9c2e40607 .e .e) (.n 0x9105da42030384 .e .e)))) (.n 0x9115c2c3850384 (.n 0x9115a2c3850984 (.n 0x9111c2c3850607 (.n 0x9111a303850607 (.n 0x9111a2c4840607 .e .e) .e) (.n 0x9111d9c2840607 .e .e)) (.n 0x9115a2f3850804 (.n 0x9115a2c4840384 .e .e) (.n 0x9115a303850384 .e .e))) (.n 0x9b05a303850604 (.n 0x9b05a2c3e5080c (.n 0x9b05a2c385c80c (.n 0x9115d9c2840384 .e .e) .e) (.n 0x9b05a2c4840604 .e .e)) (.n 0xa105a2c384060b (.n 0x9b15a2c3850804 .e .e) (.n 0xa105a2c3e40607 .e .e))))) (.n 0x4882d161c284c60b (.n 0xad15a2c2840384 (.n 0xad05a2c2e40607 (.n 0xa115a2c3840384 (.n 0xa105d9c2030384 (.n 0xa105c2c3830384 .e .e) .e) (.n 0xad05a2c284060b .e .e)) (.n 0xad05c2c2830384 (.n 0xad05a302830384 .e .e) (.n 0xad05d942030384 .e .e))) (.n 0x4882d161c284460b (.n 0x4882d161c284060a (.n 0x4882d161c2840609 (.n 0xb905a2c2030384 .e .e) .e) (.n 0x4882d161c2840707 .e .e)) (.n 0x4882d161c284c603 (.n 0x4882d161c2848604 .e .e) (.n 0x4882d161c284c605 .e .e)))) (.n 0x4882d161c3040604 (.n 0x4882d161c2e40608 (.n 0x4882d161c2c40607 (.n 0x4882d161c2a4060b (.n 0x4882d161c284c78c .e .e) .e) (.n 0x4882d161c2e40606 .e .e)) (.n 0x4882d161c2e4c80c (.n 0x4882d161c2e4060b .e .e) (.n 0x4882d161c2e5098c .e .e))) (.n 0x4882d161d284060b (.n 0x4882d161c365080c (.n 0x4882d161c325c80c .e .e) (.n 0x4882d161c365c80c .e .e)) (.n 0x4882d161e2840607 (.n 0x4882d161d2e40607 .e .e) (.n 0x4882d161f2840606 .e .e))))))
private def dead_8_c1 : BST :=
  (.n 0x4882d16252030384 (.n 0x4882d16242030584 (.n 0x4882d16213e5080c (.n 0x4882d161f325080c (.n 0x4882d161f2a40607 (.n 0x4882d161f284c80c (.n 0x4882d161f284060b .e .e) .e) (.n 0x4882d161f2e40607 .e .e)) (.n 0x4882d16202840604 (.n 0x4882d161f385098c .e .e) (.n 0x4882d1621385c80c .e .e))) (.n 0x4882d16242030385 (.n 0x4882d16242030304 (.n 0x4882d16233e5080c (.n 0x4882d1623385080c .e .e) .e) (.n 0x4882d16242030383 .e .e)) (.n 0x4882d16242030581 (.n 0x4882d16242030404 .e .e) (.n 0x4882d16242030582 .e .e)))) (.n 0x4882d1624284060b (.n 0x4882d16242630201 (.n 0x4882d1624203c607 (.n 0x4882d16242034384 (.n 0x4882d16242030587 .e .e) .e) (.n 0x4882d16242230384 .e .e)) (.n 0x4882d16242630384 (.n 0x4882d16242630202 .e .e) (.n 0x4882d16242640604 .e .e))) (.n 0x4882d1624384060b (.n 0x4882d16242e40607 (.n 0x4882d1624284c604 .e .e) (.n 0x4882d16243240604 .e .e)) (.n 0x4882d16243e40607 (.n 0x4882d1624384c604 .e .e) (.n 0x4882d16244240604 .e .e))))) (.n 0x4882d179c2844604 (.n 0x4882d16294840604 (.n 0x4882d16272e40607 (.n 0x4882d16272030384 (.n 0x4882d16272030382 (.n 0x4882d16272030381 .e .e) .e) (.n 0x4882d16272840607 .e .e)) (.n 0x4882d16273e40607 (.n 0x4882d16273840607 .e .e) (.n 0x4882d16274840607 .e .e))) (.n 0x4882d179c2840603 (.n 0x4882d16a42030384 (.n 0x4882d169c284c604 (.n 0x4882d169c284060b .e .e) .e) (.n 0x4882d171c2840604 .e .e)) (.n 0x4882d179c284060b (.n 0x4882d179c2840605 .e .e) (.n 0x4882d179c284078c .e .e)))) (.n 0x4882d17ac385c80c (.n 0x4882d17a42030202 (.n 0x4882d179f385080c (.n 0x4882d179c2e5080c (.n 0x4882d179c284c604 .e .e) .e) (.n 0x4882d17a42030201 .e .e)) (.n 0x4882d17a42840604 (.n 0x4882d17a42030384 .e .e) (.n 0x4882d17a43840604 .e .e))) (.n 0x4882d181c2830383 (.n 0x4882d17ac4840604 (.n 0x4882d17ac3e5080c .e .e) (.n 0x4882d181c2830304 .e .e)) (.n 0x4882d181c2830404 (.n 0x4882d181c2830385 .e .e) (.n 0x4882d181c2830581 .e .e))))))
private def dead_8_c2 : BST :=
  (.n 0x4882d199c284c604 (.n 0x4882d181f2840607 (.n 0x4882d181c2e30382 (.n 0x4882d181c284060b (.n 0x4882d181c2834384 (.n 0x4882d181c2830587 (.n 0x4882d181c2830584 .e .e) .e) (.n 0x4882d181c283c607 .e .e)) (.n 0x4882d181c2a30384 (.n 0x4882d181c284c604 .e .e) (.n 0x4882d181c2e30381 .e .e))) (.n 0x4882d181d2830384 (.n 0x4882d181c2e50607 (.n 0x4882d181c2e40607 (.n 0x4882d181c2e30384 .e .e) .e) (.n 0x4882d181c3250604 .e .e)) (.n 0x4882d181f2830382 (.n 0x4882d181f2830381 .e .e) (.n 0x4882d181f2830384 .e .e)))) (.n 0x4882d182c385c607 (.n 0x4882d18242030384 (.n 0x4882d1824181c201 (.n 0x4882d18213850604 (.n 0x4882d181f3850607 .e .e) .e) (.n 0x4882d1824181c202 .e .e)) (.n 0x4882d18243830384 (.n 0x4882d18242830384 .e .e) (.n 0x4882d182c385060b .e .e))) (.n 0x4882d199c2830201 (.n 0x4882d182f3850604 (.n 0x4882d182c4830384 (.n 0x4882d182c3e50607 .e .e) .e) (.n 0x4882d189c2830384 .e .e)) (.n 0x4882d199c2830384 (.n 0x4882d199c2830202 .e .e) (.n 0x4882d199c2840604 .e .e))))) (.n 0x4882e161c284c604 (.n 0x4882dda2c385c80c (.n 0x4882d56242030384 (.n 0x4882d19b03850604 (.n 0x4882d19af3850604 (.n 0x4882d19ac3850604 .e .e) .e) (.n 0x4882d561c284c604 .e .e)) (.n 0x4882d581c2830384 (.n 0x4882d579c2840604 .e .e) (.n 0x4882d961c2840604 .e .e))) (.n 0x4882e161c2830383 (.n 0x4882dda303850604 (.n 0x4882dda2c4840604 (.n 0x4882dda2c3e5080c .e .e) .e) (.n 0x4882e161c2830304 .e .e)) (.n 0x4882e161c2830584 (.n 0x4882e161c2830404 .e .e) (.n 0x4882e161c283c607 .e .e)))) (.n 0x4882e161f2830384 (.n 0x4882e161c2e50607 (.n 0x4882e161c2e30384 (.n 0x4882e161c2e30382 (.n 0x4882e161c2e30381 .e .e) .e) (.n 0x4882e161c2e40607 .e .e)) (.n 0x4882e161f2830381 (.n 0x4882e161c3250604 .e .e) (.n 0x4882e161f2830382 .e .e))) (.n 0x4882e1624181c201 (.n 0x4882e161f3850607 (.n 0x4882e161f2840607 .e .e) (.n 0x4882e16213850604 .e .e)) (.n 0x4882e16242030384 (.n 0x4882e1624181c202 .e .e) (.n 0x4882e16242830384 .e .e))))))
private def dead_8_c3 : BST :=
  (.n 0x4882ed09c2840604 (.n 0x4882ece142030404 (.n 0x4882e1a2c385c607 (.n 0x4882e179c2840604 (.n 0x4882e179c2830202 (.n 0x4882e179c2830201 (.n 0x4882e169c2830384 .e .e) .e) (.n 0x4882e179c2830384 .e .e)) (.n 0x4882e181c2830384 (.n 0x4882e17ac3850604 .e .e) (.n 0x4882e1a2c385060b .e .e))) (.n 0x4882e9a2c3850604 (.n 0x4882e1a2f3850604 (.n 0x4882e1a2c4830384 (.n 0x4882e1a2c3e50607 .e .e) .e) (.n 0x4882e1bac3850604 .e .e)) (.n 0x4882ece142030304 (.n 0x4882e9c2c3850604 .e .e) (.n 0x4882ece142030383 .e .e)))) (.n 0x4882ece172030382 (.n 0x4882ece142630202 (.n 0x4882ece142230384 (.n 0x4882ece14203c607 (.n 0x4882ece142030584 .e .e) .e) (.n 0x4882ece142630201 .e .e)) (.n 0x4882ece142640604 (.n 0x4882ece142630384 .e .e) (.n 0x4882ece172030381 .e .e))) (.n 0x4882ecf942030381 (.n 0x4882ece172840607 (.n 0x4882ece172030384 .e .e) (.n 0x4882ece192840604 .e .e)) (.n 0x4882ecf942030384 (.n 0x4882ecf942030382 .e .e) (.n 0x4882ecf9c2840607 .e .e))))) (.n 0x4882f5a1c2840604 (.n 0x4882ed79c2840604 (.n 0x4882ed61c284c604 (.n 0x4882ed2142030384 (.n 0x4882ed210181c202 (.n 0x4882ed210181c201 .e .e) .e) (.n 0x4882ed21c2030384 .e .e)) (.n 0x4882ed61f2840607 (.n 0x4882ed61c2e40607 .e .e) (.n 0x4882ed6242030384 .e .e))) (.n 0x4882eda1f2840607 (.n 0x4882eda1c284c604 (.n 0x4882eda1c284060b (.n 0x4882ed81c2830384 .e .e) .e) (.n 0x4882eda1c2e40607 .e .e)) (.n 0x4882edb9c2840604 (.n 0x4882eda242030384 .e .e) (.n 0x4882edc1c2830384 .e .e)))) (.n 0x4882f9d9c2830384 (.n 0x4882f961c2830384 (.n 0x4882f8e14181c202 (.n 0x4882f8e14181c201 (.n 0x4882f5d9c2840604 .e .e) .e) (.n 0x4882f8e142030384 .e .e)) (.n 0x4882f9a1c2830384 (.n 0x4882f981c2830384 .e .e) (.n 0x4882f9c1c2830384 .e .e))) (.n 0x4884d16242030384 (.n 0x4884d161c2e40607 (.n 0x4884d161c284060b .e .e) (.n 0x4884d161f2840607 .e .e)) (.n 0x4886d161c2840607 (.n 0x4884d181c2830384 .e .e) (.n 0x4888d161c2840606 .e .e))))))
private def dead_8_c4 : BST :=
  (.n 0x488905c2c3850607 (.n 0x4888d181c2830384 (.n 0x4888d1621385080c (.n 0x4888d161c2e40607 (.n 0x4888d161c284c80c (.n 0x4888d161c2840687 (.n 0x4888d161c284060b .e .e) .e) (.n 0x4888d161c2a40607 .e .e)) (.n 0x4888d161d2840607 (.n 0x4888d161c325080c .e .e) (.n 0x4888d161f2840607 .e .e))) (.n 0x4888d16243840607 (.n 0x4888d16242030384 (.n 0x4888d16242030382 (.n 0x4888d16242030381 .e .e) .e) (.n 0x4888d16242840607 .e .e)) (.n 0x4888d181c2830381 (.n 0x4888d17ac385080c .e .e) (.n 0x4888d181c2830382 .e .e)))) (.n 0x4888ece142030381 (.n 0x4888e161c2830382 (.n 0x4888dda2c385080c (.n 0x4888d182c3850607 (.n 0x4888d181c2840607 .e .e) .e) (.n 0x4888e161c2830381 .e .e)) (.n 0x4888e161c2840607 (.n 0x4888e161c2830384 .e .e) (.n 0x4888e1a2c3850607 .e .e))) (.n 0x488905a2c385098c (.n 0x4888ed61c2840607 (.n 0x4888ece142030384 (.n 0x4888ece142030382 .e .e) .e) (.n 0x4888eda1c2840607 .e .e)) (.n 0x488905a2f385080c (.n 0x488905a2c4840607 .e .e) (.n 0x488905a303850607 .e .e))))) (.n 0x488ad16213850804 (.n 0x488ad161c284c202 (.n 0x488ad161c2840587 (.n 0x488ad161c2840383 (.n 0x488ad161c2840304 (.n 0x488905d9c2840607 .e .e) .e) (.n 0x488ad161c2840385 .e .e)) (.n 0x488ad161c2840787 (.n 0x488ad161c284060b .e .e) (.n 0x488ad161c284c201 .e .e))) (.n 0x488ad161c2e50807 (.n 0x488ad161c284c804 (.n 0x488ad161c284c604 (.n 0x488ad161c284c384 .e .e) .e) (.n 0x488ad161c2e40607 .e .e)) (.n 0x488ad161f2840607 (.n 0x488ad161c3250804 .e .e) (.n 0x488ad161f3850807 .e .e)))) (.n 0x488ad179c2840604 (.n 0x488ad16243840384 (.n 0x488ad16242030384 (.n 0x488ad1624201c202 (.n 0x488ad1624201c201 .e .e) .e) (.n 0x488ad16242840384 .e .e)) (.n 0x488ad179c2840202 (.n 0x488ad179c2840201 .e .e) (.n 0x488ad179c2840384 .e .e))) (.n 0x488ad181c2830384 (.n 0x488ad181c281c201 (.n 0x488ad17ac3850804 .e .e) (.n 0x488ad181c281c202 .e .e)) (.n 0x488ad182c3850384 (.n 0x488ad181c2840384 .e .e) (.n 0x488adda2c3850804 .e .e))))))
private def dead_8_c5 : BST :=
  (.n 0x4d82d161c2840603 (.n 0x488f15a2c3850807 (.n 0x488aeda1c2840384 (.n 0x488aece14201c201 (.n 0x488ae161c2840384 (.n 0x488ae161c2830384 (.n 0x488ae161c281c202 .e .e) .e) (.n 0x488ae1a2c3850384 .e .e)) (.n 0x488aece142030384 (.n 0x488aece14201c202 .e .e) (.n 0x488aed61c2840384 .e .e))) (.n 0x488b05c2c3850384 (.n 0x488b05a2f3850804 (.n 0x488b05a2c4840384 (.n 0x488b05a2c3850984 .e .e) .e) (.n 0x488b05a303850384 .e .e)) (.n 0x488b11a2c3850807 (.n 0x488b05d9c2840384 .e .e) (.n 0x488ed161c2840607 .e .e)))) (.n 0x4b9105a2c385098c (.n 0x4982d16242030384 (.n 0x4982d161c2e40607 (.n 0x4982d161c284c604 (.n 0x4982d161c284060b .e .e) .e) (.n 0x4982d161f2840607 .e .e)) (.n 0x4982d181c2830384 (.n 0x4982d179c2840604 .e .e) (.n 0x4a82d161c2840607 .e .e))) (.n 0x4b9105c2c3850607 (.n 0x4b9105a2f385080c (.n 0x4b9105a2c4840607 .e .e) (.n 0x4b9105a303850607 .e .e)) (.n 0x4b9115a2c3850807 (.n 0x4b9105d9c2840607 .e .e) (.n 0x4c82d161c2840604 .e .e))))) (.n 0x4d82d16242030201 (.n 0x4d82d161c2e40604 (.n 0x4d82d161c284c604 (.n 0x4d82d161c284078c (.n 0x4d82d161c284060b (.n 0x4d82d161c2840605 .e .e) .e) (.n 0x4d82d161c2844604 .e .e)) (.n 0x4d82d161c2e40601 (.n 0x4d82d161c2a40604 .e .e) (.n 0x4d82d161c2e40602 .e .e))) (.n 0x4d82d161f2840602 (.n 0x4d82d161d2840604 (.n 0x4d82d161c2e5080c (.n 0x4d82d161c2e40607 .e .e) .e) (.n 0x4d82d161f2840601 .e .e)) (.n 0x4d82d161f2840607 (.n 0x4d82d161f2840604 .e .e) (.n 0x4d82d161f385080c .e .e)))) (.n 0x4d82d181c2830384 (.n 0x4d82d169c2840604 (.n 0x4d82d16242840604 (.n 0x4d82d16242030384 (.n 0x4d82d16242030202 .e .e) .e) (.n 0x4d82d16243840604 .e .e)) (.n 0x4d82d181c2830201 (.n 0x4d82d179c2840604 .e .e) (.n 0x4d82d181c2830202 .e .e))) (.n 0x4d82eda1c2840604 (.n 0x4d82d182c3850604 (.n 0x4d82d181c2840604 .e .e) (.n 0x4d82e1a2c3850604 .e .e)) (.n 0x4d8ad161c2840201 (.n 0x4d8905a2c385080c .e .e) (.n 0x4d8ad161c2840202 .e .e))))))
private def dead_8_c6 : BST :=
  (.n 0x5082d179c2840604 (.n 0x5082d161c2030581 (.n 0x4d9111a2c385080c (.n 0x4d9105a2c4840604 (.n 0x4d9105a2c385c80c (.n 0x4d8b05a2c3850804 (.n 0x4d8ad161c2840604 .e .e) .e) (.n 0x4d9105a2c3e5080c .e .e)) (.n 0x4d9105c2c3850604 (.n 0x4d9105a303850604 .e .e) (.n 0x4d9105d9c2840604 .e .e))) (.n 0x5082d161c2030304 (.n 0x4f9105a2c385080c (.n 0x4d9705a2c385080c (.n 0x4d9115a2c3850804 .e .e) .e) (.n 0x4f9b05a2c385080c .e .e)) (.n 0x5082d161c2030385 (.n 0x5082d161c2030383 .e .e) (.n 0x5082d161c2030404 .e .e)))) (.n 0x5082d161c3240604 (.n 0x5082d161c2640604 (.n 0x5082d161c2030587 (.n 0x5082d161c2030584 (.n 0x5082d161c2030582 .e .e) .e) (.n 0x5082d161c203c607 .e .e)) (.n 0x5082d161c284c604 (.n 0x5082d161c284060b .e .e) (.n 0x5082d161c2e40607 .e .e))) (.n 0x5082d161f2840607 (.n 0x5082d161f2030382 (.n 0x5082d161f2030381 (.n 0x5082d161d2030384 .e .e) .e) (.n 0x5082d161f2030384 .e .e)) (.n 0x5082d16213840604 (.n 0x5082d161f3840607 .e .e) (.n 0x5082d16242030384 .e .e))))) (.n 0x508905a2c3840607 (.n 0x5082e161c181c202 (.n 0x5082d181c2830384 (.n 0x5082d181c181c202 (.n 0x5082d181c181c201 (.n 0x5082d17ac3840604 .e .e) .e) (.n 0x5082d181c2030384 .e .e)) (.n 0x5082dda2c3840604 (.n 0x5082d182c3830384 .e .e) (.n 0x5082e161c181c201 .e .e))) (.n 0x5082ece10181c202 (.n 0x5082e1a2c3830384 (.n 0x5082e161c2830384 (.n 0x5082e161c2030384 .e .e) .e) (.n 0x5082ece10181c201 .e .e)) (.n 0x5082ed61c2030384 (.n 0x5082ece142030384 .e .e) (.n 0x5082eda1c2030384 .e .e)))) (.n 0x509105c2c3830384 (.n 0x508b05a2c3840384 (.n 0x508ad161c2030384 (.n 0x508ad161c201c202 (.n 0x508ad161c201c201 .e .e) .e) (.n 0x508ad161c2840384 .e .e)) (.n 0x509105a2c3e40607 (.n 0x509105a2c384060b .e .e) (.n 0x509105a303830384 .e .e))) (.n 0x509705a2c3840607 (.n 0x509111a2c3840607 (.n 0x509105d9c2030384 .e .e) (.n 0x509115a2c3840384 .e .e)) (.n 0x529105a2c3840607 (.n 0x509b05a2c3840604 .e .e) (.n 0x52a105a2c3840607 .e .e))))))
private def dead_8_c7 : BST :=
  (.n 0x5682e161c2830384 (.n 0x5682d161c284060b (.n 0x5682d16142030587 (.n 0x5682d16142030404 (.n 0x5682d16142030383 (.n 0x5682d16142030304 (.n 0x54a105a2c3840604 .e .e) .e) (.n 0x5682d16142030385 .e .e)) (.n 0x5682d16142030582 (.n 0x5682d16142030581 .e .e) (.n 0x5682d16142030584 .e .e))) (.n 0x5682d16172030382 (.n 0x5682d16152030384 (.n 0x5682d16142640604 (.n 0x5682d1614203c607 .e .e) .e) (.n 0x5682d16172030381 .e .e)) (.n 0x5682d16172840607 (.n 0x5682d16172030384 .e .e) (.n 0x5682d16192840604 .e .e)))) (.n 0x5682d1814181c202 (.n 0x5682d16242030384 (.n 0x5682d161f2840607 (.n 0x5682d161c2e40607 (.n 0x5682d161c284c604 .e .e) .e) (.n 0x5682d16212840604 .e .e)) (.n 0x5682d17ac2840604 (.n 0x5682d179c2840604 .e .e) (.n 0x5682d1814181c201 .e .e))) (.n 0x5682dda2c2840604 (.n 0x5682d181c2830384 (.n 0x5682d18142030384 .e .e) (.n 0x5682d182c2830384 .e .e)) (.n 0x5682e1614181c202 (.n 0x5682e1614181c201 .e .e) (.n 0x5682e16142030384 .e .e))))) (.n 0x569111a2c2840607 (.n 0x568ad1614201c202 (.n 0x5682ed6142030384 (.n 0x5682eca10181c202 (.n 0x5682eca10181c201 (.n 0x5682e1a2c2830384 .e .e) .e) (.n 0x5682ece142030384 .e .e)) (.n 0x568905a2c2840607 (.n 0x5682eda142030384 .e .e) (.n 0x568ad1614201c201 .e .e))) (.n 0x569105a2c2e40607 (.n 0x568b05a2c2840384 (.n 0x568ad161c2840384 (.n 0x568ad16142030384 .e .e) .e) (.n 0x569105a2c284060b .e .e)) (.n 0x569105c2c2830384 (.n 0x569105a302830384 .e .e) (.n 0x569105d942030384 .e .e)))) (.n 0x5c82d1610181c201 (.n 0x589105a2c2840607 (.n 0x569b05a2c2840604 (.n 0x569705a2c2840607 (.n 0x569115a2c2840384 .e .e) .e) (.n 0x56a105a2c2030384 .e .e)) (.n 0x5a82d161c2840604 (.n 0x58ad05a2c2840607 .e .e) (.n 0x5aad05a2c2840604 .e .e))) (.n 0x5c82d16242030384 (.n 0x5c82d16142030384 (.n 0x5c82d1610181c202 .e .e) (.n 0x5c82d161c2030384 .e .e)) (.n 0x5ca105a2c2030384 (.n 0x5c9105a2c2030384 .e .e) (.n 0x5cad05a2c2030384 .e .e))))))
private def dead_8 : BST :=
  (.n 0x4888d161c2840608 (.n 0x4882d181c2830582 (.n 0x4882d161f2840608 dead_8_c0 dead_8_c1) (.n 0x4882e16243830384 dead_8_c2 dead_8_c3)) (.n 0x4d8ad161c2840384 (.n 0x488ae161c281c201 dead_8_c4 dead_8_c5) (.n 0x5482d161c2840604 dead_8_c6 dead_8_c7)))
private def dead_9_c0 : BST :=
  (.n 0x244168b0e142030587 (.n 0x488ad161c2840384 (.n 0x4882d179c2840604 (.n 0x4882d161c2e40607 (.n 0x4882d161c284c604 (.n 0x4882d161c284060b .e .e) .e) (.n 0x4882d16242030384 (.n 0x4882d161f2840607 .e .e) .e)) (.n 0x4882ece142030384 (.n 0x4882e161c2830384 (.n 0x4882d181c2830384 .e .e) .e) (.n 0x4888d161c2840607 .e .e))) (.n 0x244168b0e142030385 (.n 0x5682d16142030384 (.n 0x5082d161c2030384 (.n 0x4d82d161c2840604 .e .e) .e) (.n 0x244168b0e142030383 (.n 0x244168b0e142030304 .e .e) .e)) (.n 0x244168b0e142030582 (.n 0x244168b0e142030581 (.n 0x244168b0e142030404 .e .e) .e) (.n 0x244168b0e142030584 .e .e)))) (.n 0x244168b0e172030384 (.n 0x244168b0e142630384 (.n 0x244168b0e142230384 (.n 0x244168b0e14203c607 (.n 0x244168b0e142034384 .e .e) .e) (.n 0x244168b0e142630202 (.n 0x244168b0e142630201 .e .e) .e)) (.n 0x244168b0e172030381 (.n 0x244168b0e152030384 (.n 0x244168b0e142640604 .e .e) .e) (.n 0x244168b0e172030382 .e .e))) (.n 0x244168b0f942030384 (.n 0x244168b0e942030384 (.n 0x244168b0e192840604 (.n 0x244168b0e172840607 .e .e) .e) (.n 0x244168b0f942030382 (.n 0x244168b0f942030381 .e .e) .e)) (.n 0x244168b1210181c201 (.n 0x244168b109c2840604 (.n 0x244168b0f9c2840607 .e .e) .e) (.n 0x244168b1210181c202 .e .e)))))
private def dead_9_c1 : BST :=
  (.n 0x244468b0e142030381 (.n 0x24416ab0e142030384 (.n 0x244168bd61c2840604 (.n 0x244168bce142030201 (.n 0x244168b4e142030384 (.n 0x244168b121c2030384 .e .e) .e) (.n 0x244168bce142030384 (.n 0x244168bce142030202 .e .e) .e)) (.n 0x244168c0e142030384 (.n 0x244168c0e14181c202 (.n 0x244168c0e14181c201 .e .e) .e) (.n 0x244168c161c2830384 .e .e))) (.n 0x24417670a10181c201 (.n 0x244170b0e14181c202 (.n 0x244170b0e14181c201 (.n 0x24416ed161c2840604 .e .e) .e) (.n 0x244170d161c2830384 (.n 0x244170b0e142030384 .e .e) .e)) (.n 0x244176d0e142030384 (.n 0x244176b0e142030384 (.n 0x24417670a10181c202 .e .e) .e) (.n 0x244268b0e142030384 .e .e)))) (.n 0x26c168b0e142030202 (.n 0x244568b0e142030384 (.n 0x244482d161c2840607 (.n 0x244468b0e142030384 (.n 0x244468b0e142030382 .e .e) .e) (.n 0x244568b0e14201c202 (.n 0x244568b0e14201c201 .e .e) .e)) (.n 0x25c882d161c2840607 (.n 0x24c168b0e142030384 (.n 0x244582d161c2840384 .e .e) .e) (.n 0x26c168b0e142030201 .e .e))) (.n 0x284882d161c2030384 (.n 0x284168b0e10181c201 (.n 0x26c882d161c2840604 (.n 0x26c168b0e142030384 .e .e) .e) (.n 0x284168b0e142030384 (.n 0x284168b0e10181c202 .e .e) .e)) (.n 0x2b4168b0e142030384 (.n 0x2b4168b0a10181c202 (.n 0x2b4168b0a10181c201 .e .e) .e) (.n 0x2b4882d16142030384 .e .e)))))
private def dead_9 : BST :=
  (.n 0x244168b12142030384 dead_9_c0 dead_9_c1)
private def dead_10 : BST :=
  (.n 0x1220b45870a10181c201 (.n 0x244168b0e142030384 .e .e) (.n 0x1220b45870a10181c202 .e .e))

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
private theorem hvalid_3_c0 : allBST (checkState dead_3 3) dead_4_c0 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_3_c1 : allBST (checkState dead_3 3) dead_4_c1 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_3 : allBST (checkState dead_3 3) dead_4 = true := by
  simp only [dead_4, allBST, hvalid_3_c0, hvalid_3_c1, Bool.and_true]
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
private theorem hvalid_4_c4 : allBST (checkState dead_4 4) dead_5_c4 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_4_c5 : allBST (checkState dead_4 4) dead_5_c5 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_4_c6 : allBST (checkState dead_4 4) dead_5_c6 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_4_c7 : allBST (checkState dead_4 4) dead_5_c7 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_4 : allBST (checkState dead_4 4) dead_5 = true := by
  simp only [dead_5, allBST, hvalid_4_c0, hvalid_4_c1, hvalid_4_c2, hvalid_4_c3, hvalid_4_c4, hvalid_4_c5, hvalid_4_c6, hvalid_4_c7, Bool.and_true]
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
private theorem hvalid_5_c8 : allBST (checkState dead_5 5) dead_6_c8 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c9 : allBST (checkState dead_5 5) dead_6_c9 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c10 : allBST (checkState dead_5 5) dead_6_c10 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c11 : allBST (checkState dead_5 5) dead_6_c11 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c12 : allBST (checkState dead_5 5) dead_6_c12 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c13 : allBST (checkState dead_5 5) dead_6_c13 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c14 : allBST (checkState dead_5 5) dead_6_c14 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c15 : allBST (checkState dead_5 5) dead_6_c15 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c16 : allBST (checkState dead_5 5) dead_6_c16 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c17 : allBST (checkState dead_5 5) dead_6_c17 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c18 : allBST (checkState dead_5 5) dead_6_c18 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c19 : allBST (checkState dead_5 5) dead_6_c19 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c20 : allBST (checkState dead_5 5) dead_6_c20 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c21 : allBST (checkState dead_5 5) dead_6_c21 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c22 : allBST (checkState dead_5 5) dead_6_c22 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c23 : allBST (checkState dead_5 5) dead_6_c23 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c24 : allBST (checkState dead_5 5) dead_6_c24 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c25 : allBST (checkState dead_5 5) dead_6_c25 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c26 : allBST (checkState dead_5 5) dead_6_c26 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c27 : allBST (checkState dead_5 5) dead_6_c27 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c28 : allBST (checkState dead_5 5) dead_6_c28 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c29 : allBST (checkState dead_5 5) dead_6_c29 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c30 : allBST (checkState dead_5 5) dead_6_c30 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c31 : allBST (checkState dead_5 5) dead_6_c31 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5 : allBST (checkState dead_5 5) dead_6 = true := by
  simp only [dead_6, allBST, hvalid_5_c0, hvalid_5_c1, hvalid_5_c2, hvalid_5_c3, hvalid_5_c4, hvalid_5_c5, hvalid_5_c6, hvalid_5_c7, hvalid_5_c8, hvalid_5_c9, hvalid_5_c10, hvalid_5_c11, hvalid_5_c12, hvalid_5_c13, hvalid_5_c14, hvalid_5_c15, hvalid_5_c16, hvalid_5_c17, hvalid_5_c18, hvalid_5_c19, hvalid_5_c20, hvalid_5_c21, hvalid_5_c22, hvalid_5_c23, hvalid_5_c24, hvalid_5_c25, hvalid_5_c26, hvalid_5_c27, hvalid_5_c28, hvalid_5_c29, hvalid_5_c30, hvalid_5_c31, Bool.and_true]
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
private theorem hvalid_6_c8 : allBST (checkState dead_6 6) dead_7_c8 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c9 : allBST (checkState dead_6 6) dead_7_c9 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c10 : allBST (checkState dead_6 6) dead_7_c10 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c11 : allBST (checkState dead_6 6) dead_7_c11 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c12 : allBST (checkState dead_6 6) dead_7_c12 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c13 : allBST (checkState dead_6 6) dead_7_c13 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c14 : allBST (checkState dead_6 6) dead_7_c14 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c15 : allBST (checkState dead_6 6) dead_7_c15 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c16 : allBST (checkState dead_6 6) dead_7_c16 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c17 : allBST (checkState dead_6 6) dead_7_c17 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c18 : allBST (checkState dead_6 6) dead_7_c18 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c19 : allBST (checkState dead_6 6) dead_7_c19 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c20 : allBST (checkState dead_6 6) dead_7_c20 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c21 : allBST (checkState dead_6 6) dead_7_c21 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c22 : allBST (checkState dead_6 6) dead_7_c22 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c23 : allBST (checkState dead_6 6) dead_7_c23 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c24 : allBST (checkState dead_6 6) dead_7_c24 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c25 : allBST (checkState dead_6 6) dead_7_c25 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c26 : allBST (checkState dead_6 6) dead_7_c26 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c27 : allBST (checkState dead_6 6) dead_7_c27 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c28 : allBST (checkState dead_6 6) dead_7_c28 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c29 : allBST (checkState dead_6 6) dead_7_c29 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c30 : allBST (checkState dead_6 6) dead_7_c30 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c31 : allBST (checkState dead_6 6) dead_7_c31 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6 : allBST (checkState dead_6 6) dead_7 = true := by
  simp only [dead_7, allBST, hvalid_6_c0, hvalid_6_c1, hvalid_6_c2, hvalid_6_c3, hvalid_6_c4, hvalid_6_c5, hvalid_6_c6, hvalid_6_c7, hvalid_6_c8, hvalid_6_c9, hvalid_6_c10, hvalid_6_c11, hvalid_6_c12, hvalid_6_c13, hvalid_6_c14, hvalid_6_c15, hvalid_6_c16, hvalid_6_c17, hvalid_6_c18, hvalid_6_c19, hvalid_6_c20, hvalid_6_c21, hvalid_6_c22, hvalid_6_c23, hvalid_6_c24, hvalid_6_c25, hvalid_6_c26, hvalid_6_c27, hvalid_6_c28, hvalid_6_c29, hvalid_6_c30, hvalid_6_c31, Bool.and_true]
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
private theorem hvalid_7_c2 : allBST (checkState dead_7 7) dead_8_c2 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_7_c3 : allBST (checkState dead_7 7) dead_8_c3 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_7_c4 : allBST (checkState dead_7 7) dead_8_c4 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_7_c5 : allBST (checkState dead_7 7) dead_8_c5 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_7_c6 : allBST (checkState dead_7 7) dead_8_c6 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_7_c7 : allBST (checkState dead_7 7) dead_8_c7 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_7 : allBST (checkState dead_7 7) dead_8 = true := by
  simp only [dead_8, allBST, hvalid_7_c0, hvalid_7_c1, hvalid_7_c2, hvalid_7_c3, hvalid_7_c4, hvalid_7_c5, hvalid_7_c6, hvalid_7_c7, Bool.and_true]
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_8_c0 : allBST (checkState dead_8 8) dead_9_c0 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_8_c1 : allBST (checkState dead_8 8) dead_9_c1 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_8 : allBST (checkState dead_8 8) dead_9 = true := by
  simp only [dead_9, allBST, hvalid_8_c0, hvalid_8_c1, Bool.and_true]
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
  fun (u : Fin 6) (v : Fin 6) => (581342146 : ℕ).testBit (6 * u.val + v.val)

private def posL : List (Fin 6 × Fin 6) := [(0, 1), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 3), (2, 5), (3, 0), (3, 3), (3, 5), (4, 1), (4, 5)]

private def negL : List (Fin 6 × Fin 6) := [(0, 0), (0, 2), (0, 3), (0, 4), (0, 5), (1, 4), (1, 5), (2, 1), (2, 2), (2, 4), (3, 1), (3, 2), (3, 4), (4, 0), (4, 2), (4, 3), (4, 4), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5)]

private def samp (i : Fin 598) : Fin 6 × Fin 6 :=
  if i.val < 299 then negL.getD (i.val % 23) (0, 0)
  else posL.getD ((i.val - 299) / 23) (0, 0)

private def rawInputs : List W := [0x3fffff80001f00003e00007c0000f80001f00003e00007c0000f80001f00003e00007c0000f80001f, 0x3ffffffffffffffffffffffc000000000600000c0000180000300000600000c0000180000300000600000c000018000030000060, 0x7ffffffffffffffffc0000000000000000000000000000000380000700000e00001c0000380000700000e00001c0000380000700000e00001c0000380, 0xfffffffffffffffff8000000000000000000000000000000000000000000000001c0000380000700000e00001c0000380000700000e00001c0000380000700000e00001c00, 0x3fffffffffff00000000000000000000000000000000000000000000000000000000000000001e00003c0000780000f00001e00003c0000780000f00001e00003c0000780000f00001e000, 0x7e0000fc0001f80003f00007e0000fc0001f80003f00007e0000fc0001f80003f00007e0000, 0x3fffff800000000001fffffc00000000000000001fffffc00000022001044002088004110008220010440020880041100082200104400208800411000822001, 0x7fffff0000000000000000000000000000000000000000000000fffffe000003fffff840480080900101200202400404800809001012002024004048008090010120020240040480, 0x7fffff00000000000000000084902109204212408424810849021092042124084248108490210920421240842481084902, 0x1fffffc00000000000fffffe000003fffff80000000000000000000000108004210008420010840021080042100084200108400210800421000842001084002108004, 0x2112284224508448a1089142112284224508448a1089142112284224508448a108914211228, 0x3fffff800000fffffe000000000007fffff00000000000000000000000000000000000000004000508000a1000142000284000508000a1000142000284000508000a100014200028400050]

private theorem input_rows : ∀ i : Fin 598,
    rawInputs.map (bit i) = PEqualNP.Represents.oneEach (samp i).1 (samp i).2 := by
  decide +kernel

private theorem goal_rows : ∀ i : Fin 598, bit i goal = A (samp i).1 (samp i).2 := by
  decide +kernel

private theorem rows_eval (C : Circuit) (hr : PEqualNP.Represents.Represents A C) (i : Fin 598) :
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

end PEqualNP.Outside.V_meta_124099__k11_aux

theorem PEqualNP.Outside.V_meta_124099__k11 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 581342146 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 581342146 (6 * i.val + j.val)) C →
  11 ≤ C.size) := by
  refine ⟨?_, ?_⟩
  · exact ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 11] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 3] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [6, 9] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [14, 4] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [13, 7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 12] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [8, 16] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [16, 12] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [18, 17] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [20, 15] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [21, 19] }], output := 22 } : PEqualNP.CircuitLowerBounds.Circuit), by simp [PEqualNP.MetaComplexity.Monotone2], by decide, by decide, by decide +kernel⟩
  · intro C hm _ hr
    by_contra hlt
    exact PEqualNP.Outside.V_meta_124099__k11_aux.no_small C hm (by omega) hr
