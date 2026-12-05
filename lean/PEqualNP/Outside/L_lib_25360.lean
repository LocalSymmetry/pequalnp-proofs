import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25360_aux
open PEqualNP.UniformTemplate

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

theorem dig_lt {n : Nat} (hn : 0 < n) (t a : Nat) : dig n t a < n := by
  unfold dig
  exact Nat.mod_lt _ hn

theorem const_tuples {n r : Nat} (hn : 0 < n) (p q : Nat) (hp : p < n) (hq : q < n) :
    ∀ j, j ≤ r → ∃ s t, s < n ^ r ∧ t < n ^ r ∧
      ∀ a, 1 ≤ a → a ≤ j → dig n s a = p ∧ dig n t a = q := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨0, 0, pow_pos hn r, pow_pos hn r, fun a h1 h2 => absurd h2 (by omega)⟩
  | succ j ih =>
    intro hj
    obtain ⟨s, t, hs, ht, hd⟩ := ih (by omega)
    obtain ⟨hs1, hs2, hs3⟩ := setDig_spec hn hs (a := j + 1) (by omega) hj hp
    obtain ⟨ht1, ht2, ht3⟩ := setDig_spec hn ht (a := j + 1) (by omega) hj hq
    refine ⟨setDig n s (j + 1) p, setDig n t (j + 1) q, hs1, ht1, ?_⟩
    intro a ha1 ha2
    by_cases hja : a = j + 1
    · subst hja
      exact ⟨hs2, ht2⟩
    · rw [hs3 a ha1 hja, ht3 a ha1 hja]
      exact hd a ha1 (by omega)

def ZR (n r : Nat) (P : (Nat → Nat) → (Nat → Prop) → Prop) (s t : Nat) : Prop :=
  s < n ^ r ∧ t < n ^ r ∧ ∃ f B, P f B ∧
    ∀ a, 1 ≤ a → a ≤ r → dig n s a = f (dig n t a) ∧ ¬ B (dig n s a)

theorem card_S (n r a s : Nat) (ha1 : 1 ≤ a) (har : a ≤ r) :
    (((Finset.Icc 1 r).erase a).image (fun b => dig n s b)).card + 1 ≤ r := by
  have h1 := Finset.card_image_le (s := (Finset.Icc 1 r).erase a) (f := fun b => dig n s b)
  have h2 : ((Finset.Icc 1 r).erase a).card = r - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_Icc.2 ⟨ha1, har⟩), Nat.card_Icc]
    omega
  omega

end PEqualNP.Outside.L_lib_25360_aux

theorem PEqualNP.Outside.L_lib_25360 :
∀ (r n m m' : ℕ) (P : (ℕ → ℕ) → (ℕ → Prop) → Prop), 1 ≤ r → 1 ≤ n →
  (∀ f B, P f B → (∀ q : ℕ, q < n → f q < n) ∧ (∀ p : ℕ, p < n → ∃ q : ℕ, q < n ∧ f q = p) ∧ (∀ q q' : ℕ, q < n → q' < n → f q = f q' → q = q')) →
  (∀ f B, P f B → ∀ q q' : ℕ, q < n → q' < n → ¬ B (f q) → ¬ B (f q') → PEqualNP.UniformTemplate.adj m (f q) (f q') = PEqualNP.UniformTemplate.adj m' q q') →
  (∀ f B, P f B → ∀ S : Finset ℕ, S.card + 1 ≤ r → (∀ p ∈ S, p < n ∧ ¬ B p) →
    ∃ f' B', P f' B' ∧ (∀ p ∈ S, ¬ B' p) ∧ (∀ p : ℕ, p < n → B p → ¬ B' p) ∧ (∀ q : ℕ, q < n → f q ∈ S → f' q = f q) ∧ (∀ q : ℕ, q < n → B (f q) → B (f' q))) →
  (∃ f B, P f B ∧ ∃ p : ℕ, p < n ∧ ¬ B p) →
  ∃ Z : ℕ → ℕ → Prop,
    (∀ s t : ℕ, Z s t → s < n ^ r ∧ t < n ^ r) ∧
    (∀ s t : ℕ, Z s t → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
      ((PEqualNP.UniformTemplate.dig n s a = PEqualNP.UniformTemplate.dig n s b ↔ PEqualNP.UniformTemplate.dig n t a = PEqualNP.UniformTemplate.dig n t b) ∧
       PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n s a) (PEqualNP.UniformTemplate.dig n s b) = PEqualNP.UniformTemplate.adj m' (PEqualNP.UniformTemplate.dig n t a) (PEqualNP.UniformTemplate.dig n t b))) ∧
    (∀ s t : ℕ, Z s t → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n → ∃ w : ℕ, w < n ∧ Z (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig n t a w)) ∧
    (∀ s t : ℕ, Z s t → ∀ a w : ℕ, 1 ≤ a → a ≤ r → w < n → ∃ v : ℕ, v < n ∧ Z (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig n t a w)) ∧
    (∃ s t : ℕ, Z s t) := by
  intro r n m m' P hr hn1 hfam hiso hmove hex
  have hn : 0 < n := by omega
  refine ⟨PEqualNP.Outside.L_lib_25360_aux.ZR n r P, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t hZ
    exact ⟨hZ.1, hZ.2.1⟩
  · intro s t hZ a b ha1 ha2 hb1 hb2
    obtain ⟨_, _, f, B, hP, hd⟩ := hZ
    obtain ⟨_, _, hinj⟩ := hfam f B hP
    obtain ⟨ea, nBa⟩ := hd a ha1 ha2
    obtain ⟨eb, nBb⟩ := hd b hb1 hb2
    have hta := PEqualNP.Outside.L_lib_25360_aux.dig_lt hn t a
    have htb := PEqualNP.Outside.L_lib_25360_aux.dig_lt hn t b
    rw [ea] at nBa
    rw [eb] at nBb
    rw [ea, eb]
    refine ⟨⟨fun h => hinj _ _ hta htb h, fun h => by rw [h]⟩, ?_⟩
    exact hiso f B hP _ _ hta htb nBa nBb
  · intro s t hZ a v ha1 ha2 hv
    obtain ⟨hs, ht, f, B, hP, hd⟩ := hZ
    obtain ⟨_, hsurj, _⟩ := hfam f B hP
    obtain ⟨hs1, hs2, hs3⟩ := PEqualNP.Outside.L_lib_25360_aux.setDig_spec hn hs ha1 ha2 hv
    by_cases hB : B v
    · have hS : ∀ p ∈ ((Finset.Icc 1 r).erase a).image (fun b => PEqualNP.UniformTemplate.dig n s b),
          p < n ∧ ¬ B p := by
        intro p hp
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hp
        obtain ⟨_, hb2⟩ := Finset.mem_erase.1 hb
        obtain ⟨hb3, hb4⟩ := Finset.mem_Icc.1 hb2
        exact ⟨PEqualNP.Outside.L_lib_25360_aux.dig_lt hn s b, (hd b hb3 hb4).2⟩
      obtain ⟨f', B', hP', c2, c3, c4, _⟩ := hmove f B hP _
        (PEqualNP.Outside.L_lib_25360_aux.card_S n r a s ha1 ha2) hS
      obtain ⟨_, hsurj', _⟩ := hfam f' B' hP'
      obtain ⟨w, hw, hfw⟩ := hsurj' v hv
      obtain ⟨ht1, ht2, ht3⟩ := PEqualNP.Outside.L_lib_25360_aux.setDig_spec hn ht ha1 ha2 hw
      refine ⟨w, hw, hs1, ht1, f', B', hP', ?_⟩
      intro b hb1 hb2
      by_cases hba : b = a
      · subst hba
        rw [hs2, ht2]
        exact ⟨hfw.symm, c3 v hv hB⟩
      · rw [hs3 b hb1 hba, ht3 b hb1 hba]
        have hmem : PEqualNP.UniformTemplate.dig n s b ∈
            ((Finset.Icc 1 r).erase a).image (fun b => PEqualNP.UniformTemplate.dig n s b) :=
          Finset.mem_image.2 ⟨b, Finset.mem_erase.2 ⟨hba, Finset.mem_Icc.2 ⟨hb1, hb2⟩⟩, rfl⟩
        obtain ⟨e, _⟩ := hd b hb1 hb2
        refine ⟨?_, c2 _ hmem⟩
        rw [e] at hmem ⊢
        exact (c4 _ (PEqualNP.Outside.L_lib_25360_aux.dig_lt hn t b) hmem).symm
    · obtain ⟨w, hw, hfw⟩ := hsurj v hv
      obtain ⟨ht1, ht2, ht3⟩ := PEqualNP.Outside.L_lib_25360_aux.setDig_spec hn ht ha1 ha2 hw
      refine ⟨w, hw, hs1, ht1, f, B, hP, ?_⟩
      intro b hb1 hb2
      by_cases hba : b = a
      · subst hba
        rw [hs2, ht2]
        exact ⟨hfw.symm, hB⟩
      · rw [hs3 b hb1 hba, ht3 b hb1 hba]
        exact hd b hb1 hb2
  · intro s t hZ a w ha1 ha2 hw
    obtain ⟨hs, ht, f, B, hP, hd⟩ := hZ
    obtain ⟨hrange, _, _⟩ := hfam f B hP
    obtain ⟨ht1, ht2, ht3⟩ := PEqualNP.Outside.L_lib_25360_aux.setDig_spec hn ht ha1 ha2 hw
    by_cases hB : B (f w)
    · have hS : ∀ p ∈ ((Finset.Icc 1 r).erase a).image (fun b => PEqualNP.UniformTemplate.dig n s b),
          p < n ∧ ¬ B p := by
        intro p hp
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hp
        obtain ⟨_, hb2⟩ := Finset.mem_erase.1 hb
        obtain ⟨hb3, hb4⟩ := Finset.mem_Icc.1 hb2
        exact ⟨PEqualNP.Outside.L_lib_25360_aux.dig_lt hn s b, (hd b hb3 hb4).2⟩
      obtain ⟨f', B', hP', c2, c3, c4, c5⟩ := hmove f B hP _
        (PEqualNP.Outside.L_lib_25360_aux.card_S n r a s ha1 ha2) hS
      obtain ⟨hrange', _, _⟩ := hfam f' B' hP'
      have hv := hrange' w hw
      obtain ⟨hs1, hs2, hs3⟩ := PEqualNP.Outside.L_lib_25360_aux.setDig_spec hn hs ha1 ha2 hv
      refine ⟨f' w, hv, hs1, ht1, f', B', hP', ?_⟩
      intro b hb1 hb2
      by_cases hba : b = a
      · subst hba
        rw [hs2, ht2]
        exact ⟨rfl, c3 _ hv (c5 w hw hB)⟩
      · rw [hs3 b hb1 hba, ht3 b hb1 hba]
        have hmem : PEqualNP.UniformTemplate.dig n s b ∈
            ((Finset.Icc 1 r).erase a).image (fun b => PEqualNP.UniformTemplate.dig n s b) :=
          Finset.mem_image.2 ⟨b, Finset.mem_erase.2 ⟨hba, Finset.mem_Icc.2 ⟨hb1, hb2⟩⟩, rfl⟩
        obtain ⟨e, _⟩ := hd b hb1 hb2
        refine ⟨?_, c2 _ hmem⟩
        rw [e] at hmem ⊢
        exact (c4 _ (PEqualNP.Outside.L_lib_25360_aux.dig_lt hn t b) hmem).symm
    · have hv := hrange w hw
      obtain ⟨hs1, hs2, hs3⟩ := PEqualNP.Outside.L_lib_25360_aux.setDig_spec hn hs ha1 ha2 hv
      refine ⟨f w, hv, hs1, ht1, f, B, hP, ?_⟩
      intro b hb1 hb2
      by_cases hba : b = a
      · subst hba
        rw [hs2, ht2]
        exact ⟨rfl, hB⟩
      · rw [hs3 b hb1 hba, ht3 b hb1 hba]
        exact hd b hb1 hb2
  · obtain ⟨f, B, hP, p, hp, hBp⟩ := hex
    obtain ⟨_, hsurj, _⟩ := hfam f B hP
    obtain ⟨q, hq, hfq⟩ := hsurj p hp
    obtain ⟨s, t, hs, ht, hd⟩ :=
      PEqualNP.Outside.L_lib_25360_aux.const_tuples (r := r) hn p q hp hq r le_rfl
    refine ⟨s, t, hs, ht, f, B, hP, ?_⟩
    intro a ha1 ha2
    obtain ⟨e1, e2⟩ := hd a ha1 ha2
    rw [e1, e2]
    exact ⟨hfq.symm, hBp⟩
