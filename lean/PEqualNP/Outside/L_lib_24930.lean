import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24930_aux

open Finset

noncomputable def w : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

theorem w_prim : IsPrimitiveRoot w 3 := Complex.isPrimitiveRoot_exp 3 (by norm_num)

theorem w3 : w ^ 3 = 1 := w_prim.pow_eq_one

theorem wsum : 1 + w + w ^ 2 = 0 := by
  have h := w_prim.geom_sum_eq_zero (by norm_num : 1 < 3)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  simpa using h

theorem wpow_mod (m : ℕ) : w ^ m = w ^ (m % 3) := by
  conv_lhs => rw [← Nat.div_add_mod m 3, pow_add, pow_mul, w3, one_pow, one_mul]

theorem charsum (m : ℕ) : (∑ k : Fin 3, (w ^ k.val) ^ m) = if m % 3 = 0 then (3 : ℂ) else 0 := by
  rw [Fin.sum_univ_three]
  have e0 : (w ^ (0 : Fin 3).val) ^ m = 1 := by simp
  have e1 : (w ^ (1 : Fin 3).val) ^ m = w ^ (m % 3) := by
    rw [← wpow_mod]; simp
  have e2 : (w ^ (2 : Fin 3).val) ^ m = w ^ (2 * m % 3) := by
    rw [← wpow_mod, ← pow_mul]; rfl
  rw [e0, e1, e2]
  rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with h | h | h
  · have h' : 2 * m % 3 = 0 := by omega
    rw [h, h', if_pos rfl]; norm_num
  · have h' : 2 * m % 3 = 2 := by omega
    rw [h, h', if_neg (by norm_num), pow_one]; linear_combination wsum
  · have h' : 2 * m % 3 = 1 := by omega
    rw [h, h', if_neg (by norm_num), pow_one]; linear_combination wsum

theorem fib1 {R : Type*} [CommMonoid R] {n : ℕ} (G : Finset (Fin n × Fin n)) (x : Fin n → R) :
    (∏ e ∈ G, x e.1) = ∏ v : Fin n, x v ^ (G.filter fun p : Fin n × Fin n => p.1 = v).card := by
  rw [← Finset.prod_fiberwise G (fun p => p.1) (fun e => x e.1)]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_congr rfl (fun e he => by rw [(Finset.mem_filter.1 he).2]), Finset.prod_const]

theorem fib2 {R : Type*} [CommMonoid R] {n : ℕ} (G : Finset (Fin n × Fin n)) (x : Fin n → R) :
    (∏ e ∈ G, x e.2) = ∏ v : Fin n, x v ^ (G.filter fun p : Fin n × Fin n => p.2 = v).card := by
  rw [← Finset.prod_fiberwise G (fun p => p.2) (fun e => x e.2)]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_congr rfl (fun e he => by rw [(Finset.mem_filter.1 he).2]), Finset.prod_const]

theorem expand {R : Type*} [CommRing R] {n : ℕ} (E : Finset (Fin n × Fin n)) (x : Fin n → R) :
    (∏ e ∈ E, (x e.1 - x e.2)) = ∑ F ∈ E.powerset, (-1 : R) ^ F.card *
      ∏ v : Fin n, x v ^ (((E \ F).filter fun p : Fin n × Fin n => p.1 = v).card +
        (F.filter fun p : Fin n × Fin n => p.2 = v).card) := by
  have h1 : ∀ e ∈ E, x e.1 - x e.2 = -x e.2 + x e.1 := fun e _ => by ring
  rw [Finset.prod_congr rfl h1, Finset.prod_add]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [Finset.prod_neg, fib1, fib2]
  simp only [pow_add, Finset.prod_mul_distrib]
  ring

theorem main {n : ℕ} (E : Finset (Fin n × Fin n))
    (hE : ∀ c : Fin n → Fin 3, ∃ e ∈ E, c e.1 = c e.2) (r : Fin n → Fin 3) :
    (∑ F ∈ E.powerset,
      (if ∀ v : Fin n, (((E \ F).filter fun p : Fin n × Fin n => p.1 = v).card +
            (F.filter fun p : Fin n × Fin n => p.2 = v).card) % 3 = (r v).val
       then (-1 : ℤ) ^ F.card else 0)) = 0 := by
  have key : ∀ c : Fin n → Fin 3, (∏ e ∈ E, (w ^ (c e.1).val - w ^ (c e.2).val)) *
      ∏ v : Fin n, (w ^ (c v).val) ^ (2 * (r v).val) = 0 := by
    intro c
    obtain ⟨e, he, hc⟩ := hE c
    rw [Finset.prod_eq_zero he (by rw [hc, sub_self]), zero_mul]
  have hz : ∑ c : Fin n → Fin 3, (∏ e ∈ E, (w ^ (c e.1).val - w ^ (c e.2).val)) *
      ∏ v : Fin n, (w ^ (c v).val) ^ (2 * (r v).val) = 0 := Finset.sum_eq_zero fun c _ => key c
  have hexp : ∀ c : Fin n → Fin 3, (∏ e ∈ E, (w ^ (c e.1).val - w ^ (c e.2).val)) *
      ∏ v : Fin n, (w ^ (c v).val) ^ (2 * (r v).val) =
      ∑ F ∈ E.powerset, (-1 : ℂ) ^ F.card * ∏ v : Fin n, (w ^ (c v).val) ^
        (((E \ F).filter fun p : Fin n × Fin n => p.1 = v).card +
          (F.filter fun p : Fin n × Fin n => p.2 = v).card + 2 * (r v).val) := by
    intro c
    rw [expand E (fun v => w ^ (c v).val), Finset.sum_mul]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    simp only [pow_add]
  have hinner : ∀ F : Finset (Fin n × Fin n), (∑ c : Fin n → Fin 3, ∏ v : Fin n, (w ^ (c v).val) ^
        (((E \ F).filter fun p : Fin n × Fin n => p.1 = v).card +
          (F.filter fun p : Fin n × Fin n => p.2 = v).card + 2 * (r v).val)) =
      if ∀ v : Fin n, (((E \ F).filter fun p : Fin n × Fin n => p.1 = v).card +
            (F.filter fun p : Fin n × Fin n => p.2 = v).card) % 3 = (r v).val
       then (3 : ℂ) ^ n else 0 := by
    intro F
    rw [← Fintype.prod_sum (fun v (k : Fin 3) => (w ^ k.val) ^
        (((E \ F).filter fun p : Fin n × Fin n => p.1 = v).card +
          (F.filter fun p : Fin n × Fin n => p.2 = v).card + 2 * (r v).val))]
    simp only [charsum]
    rw [Finset.prod_ite_zero]
    have hiff : (∀ v ∈ (Finset.univ : Finset (Fin n)), (((E \ F).filter fun p : Fin n × Fin n => p.1 = v).card +
          (F.filter fun p : Fin n × Fin n => p.2 = v).card + 2 * (r v).val) % 3 = 0) ↔
        ∀ v : Fin n, (((E \ F).filter fun p : Fin n × Fin n => p.1 = v).card +
            (F.filter fun p : Fin n × Fin n => p.2 = v).card) % 3 = (r v).val := by
      constructor
      · intro h v
        have := h v (Finset.mem_univ v)
        have hr := (r v).isLt
        omega
      · intro h v _
        have := h v
        omega
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    split_ifs with ha hb hb
    · rfl
    · exact absurd (hiff.1 ha) hb
    · exact absurd (hiff.2 hb) ha
    · rfl
  rw [Finset.sum_congr rfl (fun c _ => hexp c), Finset.sum_comm] at hz
  simp only [← Finset.mul_sum, hinner] at hz
  have hcast : ((∑ F ∈ E.powerset,
      (if ∀ v : Fin n, (((E \ F).filter fun p : Fin n × Fin n => p.1 = v).card +
            (F.filter fun p : Fin n × Fin n => p.2 = v).card) % 3 = (r v).val
       then (-1 : ℤ) ^ F.card else 0) : ℤ) : ℂ) * (3 : ℂ) ^ n = 0 := by
    rw [← hz, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun F _ => ?_
    split_ifs <;> simp
  have h3 : (3 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  exact_mod_cast (mul_eq_zero.1 hcast).resolve_right h3

theorem improper {n : ℕ} (adj : Fin n → Fin n → Bool) (hs : ∀ u v, adj u v = adj v u)
    (hl : ∀ u, adj u u = false)
    (hnc : ¬ ∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) (c : Fin n → Fin 3) :
    ∃ e ∈ (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ adj p.1 p.2 = true), c e.1 = c e.2 := by
  have h : ∃ u v, adj u v = true ∧ c u = c v := by
    by_contra h0
    exact hnc ⟨c, fun u v huv hcuv => h0 ⟨u, v, huv, hcuv⟩⟩
  obtain ⟨u, v, huv, hc⟩ := h
  rcases lt_trichotomy u v with h1 | h1 | h1
  · exact ⟨(u, v), by simp [h1, huv], hc⟩
  · subst h1; rw [hl] at huv; exact absurd huv (by simp)
  · exact ⟨(v, u), by simp [h1, hs v u, huv], hc.symm⟩

end PEqualNP.Outside.L_lib_24930_aux

theorem PEqualNP.Outside.L_lib_24930 :
∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
  (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
  let E : Finset (Fin n × Fin n) := Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ adj p.1 p.2 = true
  let S : (Fin n → Fin 3) → ℤ := fun r =>
    ∑ F ∈ E.powerset,
      (if ∀ v : Fin n, (((E \ F).filter fun p : Fin n × Fin n => p.1 = v).card +
            (F.filter fun p : Fin n × Fin n => p.2 = v).card) % 3 = (r v).val
       then (-1 : ℤ) ^ F.card else 0)
  (¬ ∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) → ∀ r : Fin n → Fin 3, S r = 0 := by
  intro n adj hs hl E S hnc r
  exact PEqualNP.Outside.L_lib_24930_aux.main E
    (PEqualNP.Outside.L_lib_24930_aux.improper adj hs hl hnc) r
