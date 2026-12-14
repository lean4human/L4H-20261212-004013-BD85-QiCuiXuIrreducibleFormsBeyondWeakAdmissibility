import GramVectors

open scoped BigOperators

namespace XuYan

variable {m n r : ℕ}

abbrev Bilinear (m n : ℕ) := (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ

noncomputable def basis {n : ℕ} (i : Fin n) : Fin n → ℝ := Pi.single i 1

noncomputable def coeff (f : Fin r → Bilinear m n) (i : Fin m) (j : Fin n) : Fin r → ℝ :=
  fun a => f a (basis i) (basis j)

theorem gram_of_SOS {P : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {f : Fin r → Bilinear m n}
    (h : ∀ x y, P x y = ∑ a, (f a x y)^2) (i : Fin m) (j : Fin n) :
    gram (coeff f i j) (coeff f i j) = P (basis i) (basis j) := by
  simp [h, gram, coeff, pow_two]

theorem gram_row {P : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {f : Fin r → Bilinear m n}
    (h : ∀ x y, P x y = ∑ a, (f a x y)^2) (i : Fin m) (j l : Fin n) :
    2 * gram (coeff f i j) (coeff f i l) =
      P (basis i) (basis j + basis l) - P (basis i) (basis j) - P (basis i) (basis l) := by
  simp only [h, gram, coeff, map_add, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem gram_col {P : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {f : Fin r → Bilinear m n}
    (h : ∀ x y, P x y = ∑ a, (f a x y)^2) (i k : Fin m) (j : Fin n) :
    2 * gram (coeff f i j) (coeff f k j) =
      P (basis i + basis k) (basis j) - P (basis i) (basis j) - P (basis k) (basis j) := by
  simp only [h, gram, coeff, map_add, LinearMap.add_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem gram_rect {P : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {f : Fin r → Bilinear m n}
    (h : ∀ x y, P x y = ∑ a, (f a x y)^2) (i k : Fin m) (j l : Fin n) :
    2 * (gram (coeff f i j) (coeff f k l) + gram (coeff f i l) (coeff f k j)) =
      P (basis i + basis k) (basis j + basis l) -
      P (basis i + basis k) (basis j) - P (basis i + basis k) (basis l) -
      P (basis i) (basis j + basis l) - P (basis k) (basis j + basis l) +
      P (basis i) (basis j) + P (basis i) (basis l) + P (basis k) (basis j) + P (basis k) (basis l) := by
  simp only [h, gram, coeff, map_add, LinearMap.add_apply, ← Finset.sum_add_distrib,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring

end XuYan
