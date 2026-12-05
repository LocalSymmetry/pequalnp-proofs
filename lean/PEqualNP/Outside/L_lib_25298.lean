import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25298_aux
open PEqualNP.UniformTemplate

theorem tb_maskOf (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    split
    · rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h1 : t < N
      · have : t < N + 1 := by omega
        have : ¬ N = t := by omega
        simp_all
      · by_cases h2 : N = t
        · subst h2; simp_all
        · have h3 : ¬ t < N + 1 := by omega
          have h4 : ¬ t < N := by omega
          simp [h3, h4, h2]
    · rw [ih]
      by_cases h1 : t < N
      · have : t < N + 1 := by omega
        simp_all
      · by_cases h2 : N = t
        · subst h2; simp_all
        · have h3 : ¬ t < N + 1 := by omega
          simp [h3, h1]

theorem qA {n L i j : Nat} (Y : Nat) (hn : 0 < n) (hij : j < i) :
    (L + n ^ i * Y) / n ^ j % n = L / n ^ j % n := by
  have hp : n ^ i = n ^ j * (n * n ^ (i - j - 1)) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  rw [hp, mul_assoc, Nat.add_mul_div_left _ _ (pow_pos hn j), mul_assoc,
    Nat.add_mul_mod_self_left]

theorem qB {n L i : Nat} (Y : Nat) (hn : 0 < n) (hL : L < n ^ i) :
    (L + n ^ i * Y) / n ^ i = Y := by
  rw [Nat.add_mul_div_left _ _ (pow_pos hn i), Nat.div_eq_of_lt hL, zero_add]

theorem qC {n L i j : Nat} (Y : Nat) (hn : 0 < n) (hL : L < n ^ i) (hij : i < j) :
    (L + n ^ i * Y) / n ^ j = Y / n / n ^ (j - i - 1) := by
  have hp : n ^ j = n ^ i * n * n ^ (j - i - 1) := by
    rw [← pow_succ, ← pow_add]; congr 1; omega
  rw [hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, qB Y hn hL]

theorem setDig_spec {n t r a v : Nat} (hn : 0 < n) (ht : t < n ^ r) (ha1 : 1 ≤ a) (har : a ≤ r)
    (hv : v < n) :
    setDig n t a v < n ^ r ∧ dig n (setDig n t a v) a = v ∧
    ∀ b, 1 ≤ b → b ≠ a → dig n (setDig n t a v) b = dig n t b := by
  have hp : 0 < n ^ (a - 1) := pow_pos hn _
  have hL : t % n ^ (a - 1) < n ^ (a - 1) := Nat.mod_lt _ hp
  have hform : setDig n t a v =
      t % n ^ (a - 1) + n ^ (a - 1) * (v + n * (t / n ^ (a - 1) / n)) := by
    have h1 := Nat.mod_add_div t (n ^ (a - 1))
    have h2 := Nat.mod_add_div (t / n ^ (a - 1)) n
    unfold setDig dig
    rw [← h2, mul_add] at h1
    rw [mul_add, mul_comm (t / n ^ (a - 1) % n) (n ^ (a - 1)), mul_comm v (n ^ (a - 1))]
    generalize n ^ (a - 1) * (t / n ^ (a - 1) % n) = X at h1 ⊢
    generalize n ^ (a - 1) * (n * (t / n ^ (a - 1) / n)) = Z at h1 ⊢
    generalize n ^ (a - 1) * v = W at h1 ⊢
    generalize t % n ^ (a - 1) = L at h1 ⊢
    omega
  refine ⟨?_, ?_, ?_⟩
  · have hra : a - 1 < r := by omega
    have e1 : setDig n t a v / n ^ r = t / n ^ (a - 1) / n / n ^ (r - (a - 1) - 1) := by
      rw [hform, qC _ hn hL hra, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hv, zero_add]
    have e2 : t / n ^ r = t / n ^ (a - 1) / n / n ^ (r - (a - 1) - 1) := by
      conv_lhs => rw [← Nat.mod_add_div t (n ^ (a - 1))]
      rw [qC _ hn hL hra]
    have e3 : t / n ^ r = 0 := Nat.div_eq_of_lt ht
    by_contra hc
    push_neg at hc
    have := Nat.div_pos hc (pow_pos hn r)
    omega
  · unfold dig
    rw [hform, qB _ hn hL, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
  · intro b hb1 hba
    unfold dig
    rw [hform]
    have hne : b - 1 ≠ a - 1 := by omega
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · rw [qA _ hn h]
      conv_rhs => rw [← Nat.mod_add_div t (n ^ (a - 1))]
      rw [qA _ hn h]
    · rw [qC _ hn hL h, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hv, zero_add]
      conv_rhs => rw [← Nat.mod_add_div t (n ^ (a - 1))]
      rw [qC _ hn hL h]

theorem fold_pre (n r m : Nat) (prv : List Nat) : ∀ (rs : List Rule) (cur : List Nat),
    ∃ ys, rs.foldl (fun c rl => c ++ [evalRule n r m prv c rl]) cur = cur ++ ys
  | [], cur => ⟨[], by simp⟩
  | rl :: rest, cur => by
    obtain ⟨ys, h⟩ := fold_pre n r m prv rest (cur ++ [evalRule n r m prv cur rl])
    exact ⟨evalRule n r m prv cur rl :: ys, by rw [List.foldl_cons, h]; simp⟩

theorem fold_spec (n r m : Nat) (prv : List Nat) : ∀ (rs : List Rule) (cur : List Nat) (j : Nat)
    (rl : Rule), rs[j]? = some rl →
    (rs.foldl (fun c rl => c ++ [evalRule n r m prv c rl]) cur).getD (cur.length + j) 0 =
      evalRule n r m prv
        ((rs.foldl (fun c rl => c ++ [evalRule n r m prv c rl]) cur).take (cur.length + j)) rl
  | [], _, _, _, h => by simp at h
  | a :: rest, cur, 0, rl, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    obtain ⟨ys, hy⟩ := fold_pre n r m prv rest (cur ++ [evalRule n r m prv cur a])
    rw [List.foldl_cons, hy]
    simp [List.getD_eq_getElem?_getD]
  | a :: rest, cur, j + 1, rl, h => by
    rw [List.getElem?_cons_succ] at h
    rw [List.foldl_cons, show cur.length + (j + 1) = (cur ++ [evalRule n r m prv cur a]).length + j by
      simp only [List.length_append, List.length_singleton]; omega]
    exact fold_spec n r m prv rest _ j rl h

theorem round_spec (n r m : Nat) (rules : List Rule) (s : List Nat) (j : Nat) (rl : Rule)
    (h : rules[j]? = some rl) :
    getRel (UniformTemplate.round n r m rules s) (j + 1) =
      evalRule n r m s ((UniformTemplate.round n r m rules s).take j) rl := by
  have := fold_spec n r m s rules [] j rl h
  simp only [List.length_nil, Nat.zero_add] at this
  show (UniformTemplate.round n r m rules s).getD (j + 1 - 1) 0 = _
  rw [Nat.add_sub_cancel]
  exact this

theorem getRel_take (l : List Nat) {i j : Nat} (h1 : 1 ≤ i) (h2 : i ≤ j) :
    getRel (l.take j) i = getRel l i := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take]
  rw [if_pos (by omega)]

theorem iter_round (n r m : Nat) (rules : List Rule) : ∀ (k : Nat) (s : List Nat),
    iter n r m rules k (UniformTemplate.round n r m rules s) =
      UniformTemplate.round n r m rules (iter n r m rules k s)
  | 0, _ => rfl
  | k + 1, s => iter_round n r m rules k _

theorem iter_succ (n r m : Nat) (rules : List Rule) (j : Nat) (s : List Nat) :
    iter n r m rules (j + 1) s = UniformTemplate.round n r m rules (iter n r m rules j s) :=
  iter_round n r m rules j s

def Sem (n w : Nat) (F : Nat → Nat → Nat → Prop) : Prop :=
  ∀ t, t < n ^ 3 → (w.testBit t = true ↔ F (dig n t 1) (dig n t 2) (dig n t 3))

theorem dig_lt {n : Nat} (hn : 0 < n) (t a : Nat) : dig n t a < n := Nat.mod_lt _ hn

theorem semR {n w w' : Nat} {F : Nat → Nat → Nat → Prop} (e : w' = w) (h : Sem n w F) :
    Sem n w' F := e ▸ h

theorem semc {n w : Nat} {F G : Nat → Nat → Nat → Prop} (hn : 0 < n) (h : Sem n w F)
    (hc : ∀ x y z, x < n → y < n → z < n → (F x y z ↔ G x y z)) : Sem n w G := by
  intro t ht
  rw [h t ht]
  exact hc _ _ _ (dig_lt hn t 1) (dig_lt hn t 2) (dig_lt hn t 3)

theorem sem_mask (n : Nat) (p : Nat → Nat → Nat → Bool) :
    Sem n (maskOf (n ^ 3) fun t => p (dig n t 1) (dig n t 2) (dig n t 3))
      (fun x y z => p x y z = true) := by
  intro t ht
  rw [tb_maskOf]
  simp [ht]

theorem sem_not {n w : Nat} {F : Nat → Nat → Nat → Prop} (h : Sem n w F) :
    Sem n ((2 ^ (n ^ 3) - 1) ^^^ w) (fun x y z => ¬ F x y z) := by
  intro t ht
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  show _ ↔ ¬ F (dig n t 1) (dig n t 2) (dig n t 3)
  rw [← h t ht]
  cases w.testBit t <;> simp [ht]

theorem sem_and {n w w' : Nat} {F G : Nat → Nat → Nat → Prop} (h : Sem n w F) (h' : Sem n w' G) :
    Sem n (w &&& w') (fun x y z => F x y z ∧ G x y z) := by
  intro t ht
  rw [Nat.testBit_and, Bool.and_eq_true, h t ht, h' t ht]

theorem sem_or {n w w' : Nat} {F G : Nat → Nat → Nat → Prop} (h : Sem n w F) (h' : Sem n w' G) :
    Sem n (w ||| w') (fun x y z => F x y z ∨ G x y z) := by
  intro t ht
  rw [Nat.testBit_or, Bool.or_eq_true, h t ht, h' t ht]

theorem sem_ex1 {n w : Nat} {F : Nat → Nat → Nat → Prop} (hn : 0 < n) (h : Sem n w F) :
    Sem n (maskOf (n ^ 3) fun t => (List.range n).any fun v => w.testBit (setDig n t 1 v))
      (fun x y z => ∃ v, v < n ∧ F v y z) := by
  intro t ht
  rw [tb_maskOf]
  simp only [ht, decide_true, Bool.true_and, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, hw⟩
    obtain ⟨a1, a2, a3⟩ := setDig_spec (r := 3) (a := 1) hn ht le_rfl (by omega) hv
    rw [h _ a1, a2, a3 2 (by omega) (by omega), a3 3 (by omega) (by omega)] at hw
    exact ⟨v, hv, hw⟩
  · rintro ⟨v, hv, hw⟩
    obtain ⟨a1, a2, a3⟩ := setDig_spec (r := 3) (a := 1) hn ht le_rfl (by omega) hv
    refine ⟨v, hv, ?_⟩
    rw [h _ a1, a2, a3 2 (by omega) (by omega), a3 3 (by omega) (by omega)]
    exact hw

theorem sem_ex2 {n w : Nat} {F : Nat → Nat → Nat → Prop} (hn : 0 < n) (h : Sem n w F) :
    Sem n (maskOf (n ^ 3) fun t => (List.range n).any fun v => w.testBit (setDig n t 2 v))
      (fun x y z => ∃ v, v < n ∧ F x v z) := by
  intro t ht
  rw [tb_maskOf]
  simp only [ht, decide_true, Bool.true_and, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, hw⟩
    obtain ⟨a1, a2, a3⟩ := setDig_spec (r := 3) (a := 2) hn ht (by omega) (by omega) hv
    rw [h _ a1, a2, a3 1 (by omega) (by omega), a3 3 (by omega) (by omega)] at hw
    exact ⟨v, hv, hw⟩
  · rintro ⟨v, hv, hw⟩
    obtain ⟨a1, a2, a3⟩ := setDig_spec (r := 3) (a := 2) hn ht (by omega) (by omega) hv
    refine ⟨v, hv, ?_⟩
    rw [h _ a1, a2, a3 1 (by omega) (by omega), a3 3 (by omega) (by omega)]
    exact hw

theorem sem_ex3 {n w : Nat} {F : Nat → Nat → Nat → Prop} (hn : 0 < n) (h : Sem n w F) :
    Sem n (maskOf (n ^ 3) fun t => (List.range n).any fun v => w.testBit (setDig n t 3 v))
      (fun x y z => ∃ v, v < n ∧ F x y v) := by
  intro t ht
  rw [tb_maskOf]
  simp only [ht, decide_true, Bool.true_and, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨v, hv, hw⟩
    obtain ⟨a1, a2, a3⟩ := setDig_spec (r := 3) (a := 3) hn ht (by omega) le_rfl hv
    rw [h _ a1, a2, a3 1 (by omega) (by omega), a3 2 (by omega) (by omega)] at hw
    exact ⟨v, hv, hw⟩
  · rintro ⟨v, hv, hw⟩
    obtain ⟨a1, a2, a3⟩ := setDig_spec (r := 3) (a := 3) hn ht (by omega) le_rfl hv
    refine ⟨v, hv, ?_⟩
    rw [h _ a1, a2, a3 1 (by omega) (by omega), a3 2 (by omega) (by omega)]
    exact hw

theorem tdec {n t : Nat} (hn : 0 < n) (ht : t < n ^ 3) :
    dig n t 1 + dig n t 2 * n + dig n t 3 * n ^ 2 = t := by
  have h3 : t / n / n < n := by
    rw [Nat.div_div_eq_div_mul]
    apply Nat.div_lt_of_lt_mul
    calc t < n ^ 3 := ht
      _ = n * n * n := by ring
  have e1 : dig n t 1 = t % n := by simp [dig]
  have e2 : dig n t 2 = t / n % n := by simp [dig]
  have e3 : dig n t 3 = t / n / n := by
    simp only [dig, show 3 - 1 = 2 from rfl, pow_two, ← Nat.div_div_eq_div_mul]
    exact Nat.mod_eq_of_lt h3
  rw [e1, e2, e3]
  have h1 := Nat.mod_add_div t n
  have h2 := Nat.mod_add_div (t / n) n
  conv_rhs => rw [← h1, ← h2]
  ring

theorem sem_prev (n w : Nat) (hn : 0 < n) :
    Sem n w (fun x y z => w.testBit (x + y * n + z * n ^ 2) = true) := by
  intro t ht
  show _ ↔ w.testBit (dig n t 1 + dig n t 2 * n + dig n t 3 * n ^ 2) = true
  rw [tdec hn ht]

def PP (n m x : Nat) : Prop := ∀ u v : Nat, u < n → v < n → u ≠ x → v ≠ x →
    adj m x u = false → adj m x v = false → adj m u v = false

def NN (n m x : Nat) : Prop :=
  ∃ a : Nat, a < n ∧ PP n m a ∧ (∀ u : Nat, u < a → ¬ PP n m u) ∧ adj m a x = true

theorem nn_iff (n m w : Nat) :
    (∃ v, v < n ∧ (adj m v w = true ∧ (PP n m v ∧ ∀ u, u < v → ¬ PP n m u))) ↔ NN n m w := by
  constructor
  · rintro ⟨v, hv, h1, h2, h3⟩
    exact ⟨v, hv, h2, h3, h1⟩
  · rintro ⟨v, hv, h2, h3, h1⟩
    exact ⟨v, hv, h1, h2, h3⟩

theorem pp_iff (n m x : Nat) :
    (¬ ∃ v, v < n ∧ ∃ w, w < n ∧ (adj m v w = true ∧
      ((¬ (x == v) = true ∧ ¬ adj m x v = true) ∧ (¬ (x == w) = true ∧ ¬ adj m x w = true))))
      ↔ PP n m x := by
  constructor
  · intro h u v hu hv hux hvx h1 h2
    cases hc : adj m u v
    · rfl
    · exfalso
      apply h
      refine ⟨u, hu, v, hv, hc, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [beq_iff_eq]; exact fun e => hux e.symm
      · rw [h1]; exact Bool.false_ne_true
      · rw [beq_iff_eq]; exact fun e => hvx e.symm
      · rw [h2]; exact Bool.false_ne_true
  · rintro h ⟨v, hv, w, hw, h1, ⟨h2, h3⟩, ⟨h4, h5⟩⟩
    have e := h v w hv hw (fun e => h2 (beq_iff_eq.mpr e.symm)) (fun e => h4 (beq_iff_eq.mpr e.symm))
      (by simpa using h3) (by simpa using h5)
    rw [e] at h1
    exact Bool.false_ne_true h1



def TT : List Rule := [Rule.eq 1 2, Rule.not 1, Rule.E 1 2, Rule.not 3, Rule.and 2 4, Rule.eq 1 3, Rule.not 6, Rule.E 1 3, Rule.not 8, Rule.and 7 9, Rule.E 2 3, Rule.and 5 10, Rule.and 11 12, Rule.ex 3 13, Rule.ex 2 14, Rule.not 15, Rule.lt 2 1, Rule.eq 2 1, Rule.not 18, Rule.E 2 1, Rule.not 20, Rule.and 19 21, Rule.eq 2 3, Rule.not 23, Rule.not 11, Rule.and 24 25, Rule.and 22 26, Rule.and 8 27, Rule.ex 3 28, Rule.ex 1 29, Rule.not 30, Rule.and 17 31, Rule.ex 2 32, Rule.not 33, Rule.and 16 34, Rule.and 3 35, Rule.ex 1 36, Rule.lt 1 2, Rule.and 16 38, Rule.ex 1 39, Rule.not 40, Rule.and 31 41, Rule.and 20 42, Rule.ex 2 43, Rule.and 8 35, Rule.ex 1 45, Rule.and 3 44, Rule.and 37 47, Rule.and 11 46, Rule.and 37 49, Rule.prev 62, Rule.prev 59, Rule.and 23 51, Rule.ex 2 53, Rule.and 23 52, Rule.ex 2 55, Rule.and 50 54, Rule.ex 3 57, Rule.or 48 58, Rule.and 50 56, Rule.ex 3 60, Rule.or 1 61, Rule.and 1 59, Rule.not 63]

theorem main (n m k : Nat) (hn : 1 ≤ n) :
    ∀ t : Nat, t < n ^ 3 →
      (Nat.testBit (getRel (iter n 3 m TT (k + 1) (TT.map fun _ => 0)) 59) t = true ↔
        ((adj m (dig n t 1) (dig n t 2) = true ∧ NN n m (dig n t 1) ∧ NN n m (dig n t 2)) ∨
          ∃ z : Nat, z < n ∧ adj m (dig n t 2) z = true ∧ NN n m z ∧ NN n m (dig n t 2) ∧
            Nat.testBit (getRel (iter n 3 m TT k (TT.map fun _ => 0)) 62)
              (dig n t 1 + z * n + z * n ^ 2) = true)) := by
  have hn0 : 0 < n := hn
  obtain ⟨s, hs⟩ : ∃ s, s = iter n 3 m TT k (TT.map fun _ => 0) := ⟨_, rfl⟩
  rw [← hs]
  rw [iter_succ, ← hs]
  obtain ⟨F, hF⟩ : ∃ F, F = UniformTemplate.round n 3 m TT s := ⟨_, rfl⟩
  rw [← hF]
  have P : ∀ j p rl, p = j + 1 → TT[j]? = some rl →
      getRel F p = evalRule n 3 m s (F.take j) rl := by
    intro j p rl hp h
    subst hp
    rw [hF]
    exact round_spec n 3 m TT s j rl h
  have b1 : Sem n (getRel F 1) (fun x y z => (x == y) = true) := by
    rw [P 0 1 (Rule.eq 1 2) rfl rfl]
    exact sem_mask n (fun x y z => x == y)
  have b2 := semR (w' := getRel F 2) (by rw [P 1 2 (Rule.not 1) rfl rfl]; simp (disch := omega) only [evalRule, getRel_take]) (sem_not b1)
  have b3 : Sem n (getRel F 3) (fun x y z => adj m x y = true) := by
    rw [P 2 3 (Rule.E 1 2) rfl rfl]
    exact sem_mask n (fun x y z => adj m x y)
  have b4 := semR (w' := getRel F 4) (by rw [P 3 4 (Rule.not 3) rfl rfl]; simp (disch := omega) only [evalRule, getRel_take]) (sem_not b3)
  have b5 := semR (w' := getRel F 5) (by rw [P 4 5 (Rule.and 2 4) rfl rfl]; simp (disch := omega) only [evalRule, getRel_take]) (sem_and b2 b4)
  have b6 : Sem n (getRel F 6) (fun x y z => (x == z) = true) := by
    rw [P 5 6 (Rule.eq 1 3) rfl rfl]
    exact sem_mask n (fun x y z => x == z)
  have b7 := semR (w' := getRel F 7) (by rw [P 6 7 (Rule.not 6) rfl rfl]; simp (disch := omega) only [evalRule, getRel_take]) (sem_not b6)
  have b8 : Sem n (getRel F 8) (fun x y z => adj m x z = true) := by
    rw [P 7 8 (Rule.E 1 3) rfl rfl]
    exact sem_mask n (fun x y z => adj m x z)
  have b9 := semR (w' := getRel F 9) (by rw [P 8 9 (Rule.not 8) rfl rfl]; simp (disch := omega) only [evalRule, getRel_take]) (sem_not b8)
  have b10 := semR (w' := getRel F 10) (by rw [P 9 10 (Rule.and 7 9) rfl rfl]; simp (disch := omega) only [evalRule, getRel_take]) (sem_and b7 b9)
  have b11 : Sem n (getRel F 11) (fun x y z => adj m y z = true) := by
    rw [P 10 11 (Rule.E 2 3) rfl rfl]
    exact sem_mask n (fun x y z => adj m y z)
  have b12 := semR (w' := getRel F 12) (by rw [P 11 12 (Rule.and 5 10) rfl rfl]; simp (disch := omega) only [evalRule, getRel_take]) (sem_and b5 b10)
  have b13 := semR (w' := getRel F 13) (by rw [P 12 13 (Rule.and 11 12) rfl rfl]; simp (disch := omega) only [evalRule, getRel_take]) (sem_and b11 b12)
  have b14 := semR (w' := getRel F 14) (by rw [P 13 14 (Rule.ex 3 13) rfl rfl]; simp (disch := omega) only [evalRule, getRel_take]) (sem_ex3 hn0 b13)
  have b15 := semR (w' := getRel F 15) (by rw [P 14 15 (Rule.ex 2 14) rfl rfl]; simp (disch := omega) only [evalRule, getRel_take]) (sem_ex2 hn0 b14)
  have b16 := semR (w' := getRel F 16) (by rw [P 15 16 (Rule.not 15) rfl rfl]; simp (disch := omega) only [evalRule, getRel_take]) (sem_not b15)
  have c16 : Sem n (getRel F 16) (fun x y z => PP n m x) := semc hn0 b16 (fun x y z _ _ _ => pp_iff n m x)
  have b17 : Sem n (getRel F 17) (fun x y z => decide (y < x) = true) := by
    rw [P 16 17 (Rule.lt 2 1) rfl rfl]
    exact sem_mask n (fun x y z => decide (y < x))
  have b18 : Sem n (getRel F 18) (fun x y z => (y == x) = true) := by
    rw [P 17 18 (Rule.eq 2 1) rfl rfl]
    exact sem_mask n (fun x y z => y == x)
  have b19 := semR (w' := getRel F 19) (by rw [P 18 19 (Rule.not 18) rfl rfl]; simp (disch := omega) only [evalRule, getRel_take]) (sem_not b18)
  have b20 : Sem n (getRel F 20) (fun x y z => adj m y x = true) := by
    rw [P 19 20 (Rule.E 2 1) rfl rfl]
    exact sem_mask n (fun x y z => adj m y x)
  have b21 := semR (w' := getRel F 21) (by rw [P 20 21 (Rule.not 20) rfl rfl]; simp (disch := omega) only [evalRule, getRel_take]) (sem_not b20)
  have b22 := semR (w' := getRel F 22) (by rw [P 21 22 (Rule.and 19 21) rfl rfl]; simp (disch := omega) only [evalRule, getRel_take]) (sem_and b19 b21)
  have b23 : Sem n (getRel F 23) (fun x y z => (y == z) = true) := by
    rw [P 22 23 (Rule.eq 2 3) rfl rfl]
    exact sem_mask n (fun x y z => y == z)
  have b24 := semR (w' := getRel F 24) (by rw [P 23 24 (Rule.not 23) rfl rfl]; simp (disch := omega) only [evalRule, getRel_take]) (sem_not b23)
  have b25 := semR (w' := getRel F 25) (by rw [P 24 25 (Rule.not 11) rfl rfl]; simp (disch := omega) only [evalRule, getRel_take]) (sem_not b11)
  have b26 := semR (w' := getRel F 26) (by rw [P 25 26 (Rule.and 24 25) rfl rfl]; simp (disch := omega) only [evalRule, getRel_take]) (sem_and b24 b25)
  have b27 := semR (w' := getRel F 27) (by rw [P 26 27 (Rule.and 22 26) rfl rfl]; simp (disch := omega) only [evalRule, getRel_take]) (sem_and b22 b26)
  have b28 := semR (w' := getRel F 28) (by rw [P 27 28 (Rule.and 8 27) rfl rfl]; simp (disch := omega) only [evalRule, getRel_take]) (sem_and b8 b27)
  have b29 := semR (w' := getRel F 29) (by rw [P 28 29 (Rule.ex 3 28) rfl rfl]; simp (disch := omega) only [evalRule, getRel_take]) (sem_ex3 hn0 b28)
  have b30 := semR (w' := getRel F 30) (by rw [P 29 30 (Rule.ex 1 29) rfl rfl]; simp (disch := omega) only [evalRule, getRel_take]) (sem_ex1 hn0 b29)
  have b31 := semR (w' := getRel F 31) (by rw [P 30 31 (Rule.not 30) rfl rfl]; simp (disch := omega) only [evalRule, getRel_take]) (sem_not b30)
  have c31 : Sem n (getRel F 31) (fun x y z => PP n m y) := semc hn0 b31 (fun x y z _ _ _ => pp_iff n m y)
  have b32 := semR (w' := getRel F 32) (by rw [P 31 32 (Rule.and 17 31) rfl rfl]; simp (disch := omega) only [evalRule, getRel_take]) (sem_and b17 c31)
  have b33 := semR (w' := getRel F 33) (by rw [P 32 33 (Rule.ex 2 32) rfl rfl]; simp (disch := omega) only [evalRule, getRel_take]) (sem_ex2 hn0 b32)
  have b34 := semR (w' := getRel F 34) (by rw [P 33 34 (Rule.not 33) rfl rfl]; simp (disch := omega) only [evalRule, getRel_take]) (sem_not b33)
  have c34 : Sem n (getRel F 34) (fun x y z => ∀ u, u < x → ¬ PP n m u) := semc hn0 b34 (fun x y z hx _ _ => by
      constructor
      · intro h u hu hp
        exact h ⟨u, by omega, by simpa using hu, hp⟩
      · rintro h ⟨v, hv, h1, h2⟩
        exact h v (by simpa using h1) h2)
  have b35 := semR (w' := getRel F 35) (by rw [P 34 35 (Rule.and 16 34) rfl rfl]; simp (disch := omega) only [evalRule, getRel_take]) (sem_and c16 c34)
  have b36 := semR (w' := getRel F 36) (by rw [P 35 36 (Rule.and 3 35) rfl rfl]; simp (disch := omega) only [evalRule, getRel_take]) (sem_and b3 b35)
  have b37 := semR (w' := getRel F 37) (by rw [P 36 37 (Rule.ex 1 36) rfl rfl]; simp (disch := omega) only [evalRule, getRel_take]) (sem_ex1 hn0 b36)
  have c37 : Sem n (getRel F 37) (fun x y z => NN n m y) := semc hn0 b37 (fun x y z _ _ _ => nn_iff n m y)
  have b38 : Sem n (getRel F 38) (fun x y z => decide (x < y) = true) := by
    rw [P 37 38 (Rule.lt 1 2) rfl rfl]
    exact sem_mask n (fun x y z => decide (x < y))
  have b39 := semR (w' := getRel F 39) (by rw [P 38 39 (Rule.and 16 38) rfl rfl]; simp (disch := omega) only [evalRule, getRel_take]) (sem_and c16 b38)
  have b40 := semR (w' := getRel F 40) (by rw [P 39 40 (Rule.ex 1 39) rfl rfl]; simp (disch := omega) only [evalRule, getRel_take]) (sem_ex1 hn0 b39)
  have b41 := semR (w' := getRel F 41) (by rw [P 40 41 (Rule.not 40) rfl rfl]; simp (disch := omega) only [evalRule, getRel_take]) (sem_not b40)
  have c41 : Sem n (getRel F 41) (fun x y z => ∀ u, u < y → ¬ PP n m u) := semc hn0 b41 (fun x y z _ hy _ => by
      constructor
      · intro h u hu hp
        exact h ⟨u, by omega, hp, by simpa using hu⟩
      · rintro h ⟨v, hv, h1, h2⟩
        exact h v (by simpa using h2) h1)
  have b42 := semR (w' := getRel F 42) (by rw [P 41 42 (Rule.and 31 41) rfl rfl]; simp (disch := omega) only [evalRule, getRel_take]) (sem_and c31 c41)
  have b43 := semR (w' := getRel F 43) (by rw [P 42 43 (Rule.and 20 42) rfl rfl]; simp (disch := omega) only [evalRule, getRel_take]) (sem_and b20 b42)
  have b44 := semR (w' := getRel F 44) (by rw [P 43 44 (Rule.ex 2 43) rfl rfl]; simp (disch := omega) only [evalRule, getRel_take]) (sem_ex2 hn0 b43)
  have c44 : Sem n (getRel F 44) (fun x y z => NN n m x) := semc hn0 b44 (fun x y z _ _ _ => nn_iff n m x)
  have b45 := semR (w' := getRel F 45) (by rw [P 44 45 (Rule.and 8 35) rfl rfl]; simp (disch := omega) only [evalRule, getRel_take]) (sem_and b8 b35)
  have b46 := semR (w' := getRel F 46) (by rw [P 45 46 (Rule.ex 1 45) rfl rfl]; simp (disch := omega) only [evalRule, getRel_take]) (sem_ex1 hn0 b45)
  have c46 : Sem n (getRel F 46) (fun x y z => NN n m z) := semc hn0 b46 (fun x y z _ _ _ => nn_iff n m z)
  have b47 := semR (w' := getRel F 47) (by rw [P 46 47 (Rule.and 3 44) rfl rfl]; simp (disch := omega) only [evalRule, getRel_take]) (sem_and b3 c44)
  have b48 := semR (w' := getRel F 48) (by rw [P 47 48 (Rule.and 37 47) rfl rfl]; simp (disch := omega) only [evalRule, getRel_take]) (sem_and c37 b47)
  have b49 := semR (w' := getRel F 49) (by rw [P 48 49 (Rule.and 11 46) rfl rfl]; simp (disch := omega) only [evalRule, getRel_take]) (sem_and b11 c46)
  have b50 := semR (w' := getRel F 50) (by rw [P 49 50 (Rule.and 37 49) rfl rfl]; simp (disch := omega) only [evalRule, getRel_take]) (sem_and c37 b49)
  have b51 := semR (w' := getRel F 51) (by rw [P 50 51 (Rule.prev 62) rfl rfl]; rfl) (sem_prev n (getRel s 62) hn0)
  have b53 := semR (w' := getRel F 53) (by rw [P 52 53 (Rule.and 23 51) rfl rfl]; simp (disch := omega) only [evalRule, getRel_take]) (sem_and b23 b51)
  have b54 := semR (w' := getRel F 54) (by rw [P 53 54 (Rule.ex 2 53) rfl rfl]; simp (disch := omega) only [evalRule, getRel_take]) (sem_ex2 hn0 b53)
  have c54 : Sem n (getRel F 54) (fun x y z => (getRel s 62).testBit (x + z * n + z * n ^ 2) = true) := semc hn0 b54 (fun x y z _ _ hz => by
      constructor
      · rintro ⟨v, hv, h1, h2⟩
        have : v = z := by simpa using h1
        subst this
        exact h2
      · intro h
        exact ⟨z, hz, by simp, h⟩)
  have b57 := semR (w' := getRel F 57) (by rw [P 56 57 (Rule.and 50 54) rfl rfl]; simp (disch := omega) only [evalRule, getRel_take]) (sem_and b50 c54)
  have b58 := semR (w' := getRel F 58) (by rw [P 57 58 (Rule.ex 3 57) rfl rfl]; simp (disch := omega) only [evalRule, getRel_take]) (sem_ex3 hn0 b57)
  have b59 := semR (w' := getRel F 59) (by rw [P 58 59 (Rule.or 48 58) rfl rfl]; simp (disch := omega) only [evalRule, getRel_take]) (sem_or b48 b58)
  have c59 : Sem n (getRel F 59) (fun x y z => (adj m x y = true ∧ NN n m x ∧ NN n m y) ∨
      ∃ w, w < n ∧ adj m y w = true ∧ NN n m w ∧ NN n m y ∧
        (getRel s 62).testBit (x + w * n + w * n ^ 2) = true) := semc hn0 b59 (fun x y z _ _ _ => by
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨w, hw, ⟨h1, h2, h3⟩, h4⟩)
      · exact Or.inl ⟨h2, h3, h1⟩
      · exact Or.inr ⟨w, hw, h2, h3, h1, h4⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨w, hw, h1, h2, h3, h4⟩)
      · exact Or.inl ⟨h3, h1, h2⟩
      · exact Or.inr ⟨w, hw, ⟨h3, h1, h2⟩, h4⟩)
  intro t ht
  exact c59 t ht

end PEqualNP.Outside.L_lib_25298_aux

theorem PEqualNP.Outside.L_lib_25298 : ∀ n m k : ℕ, 1 ≤ n →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.and 2 4, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.not 6, PEqualNP.UniformTemplate.Rule.E 1 3, PEqualNP.UniformTemplate.Rule.not 8, PEqualNP.UniformTemplate.Rule.and 7 9, PEqualNP.UniformTemplate.Rule.E 2 3, PEqualNP.UniformTemplate.Rule.and 5 10, PEqualNP.UniformTemplate.Rule.and 11 12, PEqualNP.UniformTemplate.Rule.ex 3 13, PEqualNP.UniformTemplate.Rule.ex 2 14, PEqualNP.UniformTemplate.Rule.not 15, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.eq 2 1, PEqualNP.UniformTemplate.Rule.not 18, PEqualNP.UniformTemplate.Rule.E 2 1, PEqualNP.UniformTemplate.Rule.not 20, PEqualNP.UniformTemplate.Rule.and 19 21, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.not 11, PEqualNP.UniformTemplate.Rule.and 24 25, PEqualNP.UniformTemplate.Rule.and 22 26, PEqualNP.UniformTemplate.Rule.and 8 27, PEqualNP.UniformTemplate.Rule.ex 3 28, PEqualNP.UniformTemplate.Rule.ex 1 29, PEqualNP.UniformTemplate.Rule.not 30, PEqualNP.UniformTemplate.Rule.and 17 31, PEqualNP.UniformTemplate.Rule.ex 2 32, PEqualNP.UniformTemplate.Rule.not 33, PEqualNP.UniformTemplate.Rule.and 16 34, PEqualNP.UniformTemplate.Rule.and 3 35, PEqualNP.UniformTemplate.Rule.ex 1 36, PEqualNP.UniformTemplate.Rule.lt 1 2, PEqualNP.UniformTemplate.Rule.and 16 38, PEqualNP.UniformTemplate.Rule.ex 1 39, PEqualNP.UniformTemplate.Rule.not 40, PEqualNP.UniformTemplate.Rule.and 31 41, PEqualNP.UniformTemplate.Rule.and 20 42, PEqualNP.UniformTemplate.Rule.ex 2 43, PEqualNP.UniformTemplate.Rule.and 8 35, PEqualNP.UniformTemplate.Rule.ex 1 45, PEqualNP.UniformTemplate.Rule.and 3 44, PEqualNP.UniformTemplate.Rule.and 37 47, PEqualNP.UniformTemplate.Rule.and 11 46, PEqualNP.UniformTemplate.Rule.and 37 49, PEqualNP.UniformTemplate.Rule.prev 62, PEqualNP.UniformTemplate.Rule.prev 59, PEqualNP.UniformTemplate.Rule.and 23 51, PEqualNP.UniformTemplate.Rule.ex 2 53, PEqualNP.UniformTemplate.Rule.and 23 52, PEqualNP.UniformTemplate.Rule.ex 2 55, PEqualNP.UniformTemplate.Rule.and 50 54, PEqualNP.UniformTemplate.Rule.ex 3 57, PEqualNP.UniformTemplate.Rule.or 48 58, PEqualNP.UniformTemplate.Rule.and 50 56, PEqualNP.UniformTemplate.Rule.ex 3 60, PEqualNP.UniformTemplate.Rule.or 1 61, PEqualNP.UniformTemplate.Rule.and 1 59, PEqualNP.UniformTemplate.Rule.not 63]
  let s0 : List ℕ := PEqualNP.UniformTemplate.iter n 3 m T k (T.map fun _ => 0)
  let s1 : List ℕ := PEqualNP.UniformTemplate.iter n 3 m T (k + 1) (T.map fun _ => 0)
  let P : ℕ → Prop := fun x => ∀ u v : ℕ, u < n → v < n → u ≠ x → v ≠ x →
    PEqualNP.UniformTemplate.adj m x u = false → PEqualNP.UniformTemplate.adj m x v = false → PEqualNP.UniformTemplate.adj m u v = false
  let N : ℕ → Prop := fun x => ∃ a : ℕ, a < n ∧ P a ∧ (∀ u : ℕ, u < a → ¬ P u) ∧ PEqualNP.UniformTemplate.adj m a x = true
  ∀ t : ℕ, t < n ^ 3 →
    (Nat.testBit (PEqualNP.UniformTemplate.getRel s1 59) t = true ↔
      ((PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n t 1) (PEqualNP.UniformTemplate.dig n t 2) = true ∧ N (PEqualNP.UniformTemplate.dig n t 1) ∧ N (PEqualNP.UniformTemplate.dig n t 2)) ∨
        ∃ z : ℕ, z < n ∧ PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n t 2) z = true ∧ N z ∧ N (PEqualNP.UniformTemplate.dig n t 2) ∧
          Nat.testBit (PEqualNP.UniformTemplate.getRel s0 62) (PEqualNP.UniformTemplate.dig n t 1 + z * n + z * n ^ 2) = true)) := by
  intro n m k hn T s0 s1 P N
  exact PEqualNP.Outside.L_lib_25298_aux.main n m k hn
