import Mathlib

open scoped BigOperators RealInnerProductSpace

namespace XuYan

def gram {n : ℕ} (v w : Fin n → ℝ) : ℝ := ∑ i, v i * w i

theorem gram_comm {n : ℕ} (v w : Fin n → ℝ) : gram v w = gram w v := by
  simp [gram, mul_comm]

theorem gram_zero_vector {n : ℕ} {v : Fin n → ℝ} (h : gram v v = 0) : v = 0 := by
  funext i
  have hnonneg (j : Fin n) (hj : j ∈ Finset.univ) : 0 ≤ v j * v j := mul_self_nonneg _
  have hcoord := Finset.single_le_sum hnonneg (Finset.mem_univ i)
  change v i * v i ≤ gram v v at hcoord
  rw [h] at hcoord
  change v i = 0
  nlinarith

theorem gram_one_eq {n : ℕ} {v w : Fin n → ℝ}
    (hv : gram v v = 1) (hw : gram w w = 1) (hvw : gram v w = 1) : v = w := by
  have h : gram (v - w) (v - w) = 0 := by
    have id : gram (v - w) (v - w) = gram v v - gram v w - gram v w + gram w w := by
      simp only [gram, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, mul_comm]
      ring
    rw [id,hv,hw,hvw]
    norm_num
  exact sub_eq_zero.mp (gram_zero_vector h)

theorem card_le_of_gram {n k : ℕ} (v : Fin k → Fin n → ℝ)
    (h : ∀ i j, gram (v i) (v j) = if i = j then 1 else 0) :
    k ≤ n := by
  let w (i : Fin k) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (v i)
  have hw : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro i j
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, w, gram, mul_comm] using h i j
  simpa using hw.linearIndependent.fintype_card_le_finrank

end XuYan
