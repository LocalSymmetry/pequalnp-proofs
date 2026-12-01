import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115654_aux
open PEqualNP.UniformTemplate

theorem fold_same (rs : List Rule) (n m m' d j : Nat) (ord : Bool) (prev cur : List Nat)
    (ok : wfAux 1 d ord j rs = true) :
    rs.foldl (fun c t => c ++ [evalRule n 1 m prev c t]) cur =
    rs.foldl (fun c t => c ++ [evalRule n 1 m' prev c t]) cur := by
  induction rs generalizing j cur with
  | nil => rfl
  | cons t ts ih =>
    simp only [wfAux, Bool.and_eq_true] at ok
    have same : evalRule n 1 m prev cur t = evalRule n 1 m' prev cur t := by
      cases t with
      | E a b =>
        have h := ok.1
        simp at h
        have eq : a = b := by omega
        subst b
        simp [evalRule, adj]
      | _ => rfl
    simp only [List.foldl_cons, same]
    exact ih _ _ ok.2

theorem run_same (rs : List Rule) (h : WellFormed 1 true rs = true) (n m m' k : Nat)
    (s : List Nat) : iter n 1 m rs k s = iter n 1 m' rs k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [iter]
    have hr : round n 1 m rs s = round n 1 m' rs s := by
      exact fold_same rs n m m' rs.length 0 true s [] (by unfold WellFormed at h; simp only [Bool.and_eq_true] at h; exact h.2)
    rw [hr, ih]

theorem answers_same (rs : List Rule) (h : WellFormed 1 true rs = true) (n m m' : Nat) :
    answer n 1 m rs = answer n 1 m' rs := by
  unfold answer
  rw [run_same rs h n m m']

end PEqualNP.Outside.L_meta_115654_aux

open PEqualNP.UniformTemplate

theorem PEqualNP.Outside.L_meta_115654 : ¬ ∃ rules : List PEqualNP.UniformTemplate.Rule,
    PEqualNP.UniformTemplate.WellFormed 1 true rules = true ∧
    PEqualNP.UniformTemplate.rightTo 4 1 rules = true := by
  rintro ⟨rs, hw, hr⟩
  simp only [rightTo, List.all_eq_true, List.mem_range, beq_iff_eq] at hr
  have empty := hr 3 (by decide) 0 (by decide)
  have complete := hr 3 (by decide) 63 (by decide)
  have he : threeCol 4 0 = true := by decide
  have hc : threeCol 4 63 = false := by decide
  have hm := PEqualNP.Outside.L_meta_115654_aux.answers_same rs hw 4 0 63
  change answer 4 1 0 rs = threeCol 4 0 at empty
  change answer 4 1 63 rs = threeCol 4 63 at complete
  rw [empty, complete, he, hc] at hm
  contradiction




