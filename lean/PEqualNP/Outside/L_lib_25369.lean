import Mathlib

namespace PEqualNP.Outside.L_lib_25369_aux

theorem key (w L x y : ℕ) (c c' : ℕ → ℕ) (h : ∀ v : ℕ, v ≠ w → c v % 2 = c' v % 2)
    (hxy : ¬ (L ≤ x ∧ L ≤ y ∧ (x - L) / 8 = w ∧ (y - L) / 8 = w))
    (h1 : L ≤ x) (h2 : L ≤ y) (h3 : (x - L) / 8 = (y - L) / 8) (k : ℕ) :
    (k + c ((x - L) / 8)) % 2 = (k + c' ((x - L) / 8)) % 2 := by
  have hv : (x - L) / 8 ≠ w := fun e => hxy ⟨h1, h2, e, by rw [← h3]; exact e⟩
  rw [Nat.add_mod, h _ hv, ← Nat.add_mod]

end PEqualNP.Outside.L_lib_25369_aux

theorem PEqualNP.Outside.L_lib_25369 :
∀ (nb ne w : ℕ) (inc : ℕ → ℕ → ℕ) (c c' : ℕ → ℕ),
  (∀ v : ℕ, v ≠ w → c v % 2 = c' v % 2) →
  let L := 2 * ne
  let A : (ℕ → ℕ) → ℕ → ℕ → Prop := fun c x y =>
    (x < L ∧ y < L ∧ x / 2 = y / 2 ∧ x ≠ y) ∨
    (x < L ∧ L ≤ y ∧ (y - L) / 8 < nb ∧ ((inc ((y - L) / 8) (2 * ((y - L) / 4 % 2)) = x / 2 ∧ x % 2 = (y - L) / 2 % 2) ∨ (inc ((y - L) / 8) (2 * ((y - L) / 4 % 2) + 1) = x / 2 ∧ x % 2 = (y - L) % 2))) ∨
    (y < L ∧ L ≤ x ∧ (x - L) / 8 < nb ∧ ((inc ((x - L) / 8) (2 * ((x - L) / 4 % 2)) = y / 2 ∧ y % 2 = (x - L) / 2 % 2) ∨ (inc ((x - L) / 8) (2 * ((x - L) / 4 % 2) + 1) = y / 2 ∧ y % 2 = (x - L) % 2))) ∨
    (L ≤ x ∧ L ≤ y ∧ (x - L) / 8 = (y - L) / 8 ∧ (x - L) / 8 < nb ∧
      (((x - L) / 4 % 2 = (y - L) / 4 % 2 ∧ (x - L) % 2 = (y - L) % 2 ∧ (x - L) / 2 % 2 ≠ (y - L) / 2 % 2) ∨
       ((x - L) / 4 % 2 ≠ (y - L) / 4 % 2 ∧ ((x - L) / 2 % 2 + (x - L) % 2 + (y - L) / 2 % 2 + (y - L) % 2 + c ((x - L) / 8)) % 2 = 1)))
  ∀ x y : ℕ, ¬ (L ≤ x ∧ L ≤ y ∧ (x - L) / 8 = w ∧ (y - L) / 8 = w) → (A c x y ↔ A c' x y) := by
  intro nb ne w inc c c' h L A x y hxy
  simp only [A]
  constructor
  · rintro (H | H | H | ⟨h1, h2, h3, h4, H | ⟨H1, H2⟩⟩)
    · exact Or.inl H
    · exact Or.inr (Or.inl H)
    · exact Or.inr (Or.inr (Or.inl H))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h4, Or.inl H⟩))
    · refine Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h4, Or.inr ⟨H1, ?_⟩⟩))
      rw [← PEqualNP.Outside.L_lib_25369_aux.key w L x y c c' h hxy h1 h2 h3]
      exact H2
  · rintro (H | H | H | ⟨h1, h2, h3, h4, H | ⟨H1, H2⟩⟩)
    · exact Or.inl H
    · exact Or.inr (Or.inl H)
    · exact Or.inr (Or.inr (Or.inl H))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h4, Or.inl H⟩))
    · refine Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h4, Or.inr ⟨H1, ?_⟩⟩))
      rw [PEqualNP.Outside.L_lib_25369_aux.key w L x y c c' h hxy h1 h2 h3]
      exact H2
