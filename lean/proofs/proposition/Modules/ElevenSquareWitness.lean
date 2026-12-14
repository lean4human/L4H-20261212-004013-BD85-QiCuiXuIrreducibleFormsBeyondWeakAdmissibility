import GramExtraction

namespace XuYan

def elevenSquareForm (x y : Fin 4 → ℝ) : ℝ :=
  (x 0 * y 0)^2 + (x 1 * y 0)^2 + (x 1 * y 1)^2 +
  (x 2 * y 0)^2 + (x 2 * y 2)^2 + (x 3 * y 1)^2 +
  (x 3 * y 2)^2 + (x 3 * y 3)^2 + (x 0 * y 1 + x 0 * y 2)^2 +
  (x 0 * y 3 + x 1 * y 2)^2 + (x 1 * y 3 + x 2 * y 1)^2

section

variable {r : ℕ} {f : Fin r → Bilinear 4 4}
variable (h : ∀ x y, elevenSquareForm x y = ∑ a, (f a x y)^2)

include h

private theorem n_0 : gram (coeff f 0 0) (coeff f 0 0) = 1 := by
  simpa [elevenSquareForm, basis, Pi.single_apply] using gram_of_SOS h 0 0

private theorem n_1 : gram (coeff f 0 1) (coeff f 0 1) = 1 := by
  simpa [elevenSquareForm, basis, Pi.single_apply] using gram_of_SOS h 0 1

private theorem n_2 : gram (coeff f 0 2) (coeff f 0 2) = 1 := by
  simpa [elevenSquareForm, basis, Pi.single_apply] using gram_of_SOS h 0 2

private theorem n_3 : gram (coeff f 0 3) (coeff f 0 3) = 1 := by
  simpa [elevenSquareForm, basis, Pi.single_apply] using gram_of_SOS h 0 3

private theorem n_4 : gram (coeff f 1 0) (coeff f 1 0) = 1 := by
  simpa [elevenSquareForm, basis, Pi.single_apply] using gram_of_SOS h 1 0

private theorem n_5 : gram (coeff f 1 1) (coeff f 1 1) = 1 := by
  simpa [elevenSquareForm, basis, Pi.single_apply] using gram_of_SOS h 1 1

private theorem n_6 : gram (coeff f 1 2) (coeff f 1 2) = 1 := by
  simpa [elevenSquareForm, basis, Pi.single_apply] using gram_of_SOS h 1 2

private theorem n_7 : gram (coeff f 1 3) (coeff f 1 3) = 1 := by
  simpa [elevenSquareForm, basis, Pi.single_apply] using gram_of_SOS h 1 3

private theorem n_8 : gram (coeff f 2 0) (coeff f 2 0) = 1 := by
  simpa [elevenSquareForm, basis, Pi.single_apply] using gram_of_SOS h 2 0

private theorem n_9 : gram (coeff f 2 1) (coeff f 2 1) = 1 := by
  simpa [elevenSquareForm, basis, Pi.single_apply] using gram_of_SOS h 2 1

private theorem n_10 : gram (coeff f 2 2) (coeff f 2 2) = 1 := by
  simpa [elevenSquareForm, basis, Pi.single_apply] using gram_of_SOS h 2 2

private theorem n_11 : gram (coeff f 2 3) (coeff f 2 3) = 0 := by
  simpa [elevenSquareForm, basis, Pi.single_apply] using gram_of_SOS h 2 3

private theorem n_12 : gram (coeff f 3 0) (coeff f 3 0) = 0 := by
  simpa [elevenSquareForm, basis, Pi.single_apply] using gram_of_SOS h 3 0

private theorem n_13 : gram (coeff f 3 1) (coeff f 3 1) = 1 := by
  simpa [elevenSquareForm, basis, Pi.single_apply] using gram_of_SOS h 3 1

private theorem n_14 : gram (coeff f 3 2) (coeff f 3 2) = 1 := by
  simpa [elevenSquareForm, basis, Pi.single_apply] using gram_of_SOS h 3 2

private theorem n_15 : gram (coeff f 3 3) (coeff f 3 3) = 1 := by
  simpa [elevenSquareForm, basis, Pi.single_apply] using gram_of_SOS h 3 3

private theorem z_11 : (coeff f 2 3) = 0 := gram_zero_vector (n_11 h)

private theorem z_12 : (coeff f 3 0) = 0 := gram_zero_vector (n_12 h)

private theorem d_0_1 : gram (coeff f 0 0) (coeff f 0 1) = 0 := by
  have hx := gram_row h 0 0 1
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx]

private theorem d_0_2 : gram (coeff f 0 0) (coeff f 0 2) = 0 := by
  have hx := gram_row h 0 0 2
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx]

private theorem d_0_3 : gram (coeff f 0 0) (coeff f 0 3) = 0 := by
  have hx := gram_row h 0 0 3
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx]

private theorem d_0_4 : gram (coeff f 0 0) (coeff f 1 0) = 0 := by
  have hx := gram_col h 0 1 0
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx]

private theorem d_0_8 : gram (coeff f 0 0) (coeff f 2 0) = 0 := by
  have hx := gram_col h 0 2 0
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx]

private theorem d_0_11 : gram (coeff f 0 0) (coeff f 2 3) = 0 := by
  rw [(z_11 h)]
  simp [gram]

private theorem d_0_12 : gram (coeff f 0 0) (coeff f 3 0) = 0 := by
  rw [(z_12 h)]
  simp [gram]

private theorem d_1_2 : gram (coeff f 0 1) (coeff f 0 2) = 1 := by
  have hx := gram_row h 0 1 2
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx]

private theorem e_1_2 : (coeff f 0 1) = (coeff f 0 2) :=
  gram_one_eq (n_1 h) (n_2 h) (d_1_2 h)

private theorem d_1_3 : gram (coeff f 0 1) (coeff f 0 3) = 0 := by
  have hx := gram_row h 0 1 3
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx]

private theorem d_1_5 : gram (coeff f 0 1) (coeff f 1 1) = 0 := by
  have hx := gram_col h 0 1 1
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx]

private theorem d_1_9 : gram (coeff f 0 1) (coeff f 2 1) = 0 := by
  have hx := gram_col h 0 2 1
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx]

private theorem d_1_11 : gram (coeff f 0 1) (coeff f 2 3) = 0 := by
  rw [(z_11 h)]
  simp [gram]

private theorem d_1_12 : gram (coeff f 0 1) (coeff f 3 0) = 0 := by
  rw [(z_12 h)]
  simp [gram]

private theorem d_1_13 : gram (coeff f 0 1) (coeff f 3 1) = 0 := by
  have hx := gram_col h 0 3 1
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx]

private theorem d_2_3 : gram (coeff f 0 2) (coeff f 0 3) = 0 := by
  have hx := gram_row h 0 2 3
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx]

private theorem d_2_6 : gram (coeff f 0 2) (coeff f 1 2) = 0 := by
  have hx := gram_col h 0 1 2
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx]

private theorem d_2_10 : gram (coeff f 0 2) (coeff f 2 2) = 0 := by
  have hx := gram_col h 0 2 2
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx]

private theorem d_2_11 : gram (coeff f 0 2) (coeff f 2 3) = 0 := by
  rw [(z_11 h)]
  simp [gram]

private theorem d_2_12 : gram (coeff f 0 2) (coeff f 3 0) = 0 := by
  rw [(z_12 h)]
  simp [gram]

private theorem d_2_14 : gram (coeff f 0 2) (coeff f 3 2) = 0 := by
  have hx := gram_col h 0 3 2
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx]

private theorem d_3_7 : gram (coeff f 0 3) (coeff f 1 3) = 0 := by
  have hx := gram_col h 0 1 3
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx]

private theorem d_3_11 : gram (coeff f 0 3) (coeff f 2 3) = 0 := by
  rw [(z_11 h)]
  simp [gram]

private theorem d_3_12 : gram (coeff f 0 3) (coeff f 3 0) = 0 := by
  rw [(z_12 h)]
  simp [gram]

private theorem d_3_15 : gram (coeff f 0 3) (coeff f 3 3) = 0 := by
  have hx := gram_col h 0 3 3
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx]

private theorem d_4_5 : gram (coeff f 1 0) (coeff f 1 1) = 0 := by
  have hx := gram_row h 1 0 1
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx]

private theorem d_4_6 : gram (coeff f 1 0) (coeff f 1 2) = 0 := by
  have hx := gram_row h 1 0 2
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx]

private theorem d_4_7 : gram (coeff f 1 0) (coeff f 1 3) = 0 := by
  have hx := gram_row h 1 0 3
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx]

private theorem d_4_8 : gram (coeff f 1 0) (coeff f 2 0) = 0 := by
  have hx := gram_col h 1 2 0
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx]

private theorem d_4_11 : gram (coeff f 1 0) (coeff f 2 3) = 0 := by
  rw [(z_11 h)]
  simp [gram]

private theorem d_4_12 : gram (coeff f 1 0) (coeff f 3 0) = 0 := by
  rw [(z_12 h)]
  simp [gram]

private theorem d_5_6 : gram (coeff f 1 1) (coeff f 1 2) = 0 := by
  have hx := gram_row h 1 1 2
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx]

private theorem d_5_7 : gram (coeff f 1 1) (coeff f 1 3) = 0 := by
  have hx := gram_row h 1 1 3
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx]

private theorem d_5_9 : gram (coeff f 1 1) (coeff f 2 1) = 0 := by
  have hx := gram_col h 1 2 1
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx]

private theorem d_5_11 : gram (coeff f 1 1) (coeff f 2 3) = 0 := by
  rw [(z_11 h)]
  simp [gram]

private theorem d_5_12 : gram (coeff f 1 1) (coeff f 3 0) = 0 := by
  rw [(z_12 h)]
  simp [gram]

private theorem d_5_13 : gram (coeff f 1 1) (coeff f 3 1) = 0 := by
  have hx := gram_col h 1 3 1
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx]

private theorem d_6_7 : gram (coeff f 1 2) (coeff f 1 3) = 0 := by
  have hx := gram_row h 1 2 3
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx]

private theorem d_6_10 : gram (coeff f 1 2) (coeff f 2 2) = 0 := by
  have hx := gram_col h 1 2 2
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx]

private theorem d_6_11 : gram (coeff f 1 2) (coeff f 2 3) = 0 := by
  rw [(z_11 h)]
  simp [gram]

private theorem d_6_12 : gram (coeff f 1 2) (coeff f 3 0) = 0 := by
  rw [(z_12 h)]
  simp [gram]

private theorem d_6_14 : gram (coeff f 1 2) (coeff f 3 2) = 0 := by
  have hx := gram_col h 1 3 2
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx]

private theorem d_7_11 : gram (coeff f 1 3) (coeff f 2 3) = 0 := by
  rw [(z_11 h)]
  simp [gram]

private theorem d_7_12 : gram (coeff f 1 3) (coeff f 3 0) = 0 := by
  rw [(z_12 h)]
  simp [gram]

private theorem d_7_15 : gram (coeff f 1 3) (coeff f 3 3) = 0 := by
  have hx := gram_col h 1 3 3
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx]

private theorem d_8_9 : gram (coeff f 2 0) (coeff f 2 1) = 0 := by
  have hx := gram_row h 2 0 1
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx]

private theorem d_8_10 : gram (coeff f 2 0) (coeff f 2 2) = 0 := by
  have hx := gram_row h 2 0 2
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx]

private theorem d_8_11 : gram (coeff f 2 0) (coeff f 2 3) = 0 := by
  rw [(z_11 h)]
  simp [gram]

private theorem d_8_12 : gram (coeff f 2 0) (coeff f 3 0) = 0 := by
  rw [(z_12 h)]
  simp [gram]

private theorem d_9_10 : gram (coeff f 2 1) (coeff f 2 2) = 0 := by
  have hx := gram_row h 2 1 2
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx]

private theorem d_9_11 : gram (coeff f 2 1) (coeff f 2 3) = 0 := by
  rw [(z_11 h)]
  simp [gram]

private theorem d_9_12 : gram (coeff f 2 1) (coeff f 3 0) = 0 := by
  rw [(z_12 h)]
  simp [gram]

private theorem d_9_13 : gram (coeff f 2 1) (coeff f 3 1) = 0 := by
  have hx := gram_col h 2 3 1
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx]

private theorem d_10_11 : gram (coeff f 2 2) (coeff f 2 3) = 0 := by
  rw [(z_11 h)]
  simp [gram]

private theorem d_10_12 : gram (coeff f 2 2) (coeff f 3 0) = 0 := by
  rw [(z_12 h)]
  simp [gram]

private theorem d_10_14 : gram (coeff f 2 2) (coeff f 3 2) = 0 := by
  have hx := gram_col h 2 3 2
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx]

private theorem d_11_12 : gram (coeff f 2 3) (coeff f 3 0) = 0 := by
  rw [(z_11 h)]
  simp [gram]

private theorem d_11_13 : gram (coeff f 2 3) (coeff f 3 1) = 0 := by
  rw [(z_11 h)]
  simp [gram]

private theorem d_11_14 : gram (coeff f 2 3) (coeff f 3 2) = 0 := by
  rw [(z_11 h)]
  simp [gram]

private theorem d_11_15 : gram (coeff f 2 3) (coeff f 3 3) = 0 := by
  rw [(z_11 h)]
  simp [gram]

private theorem d_12_13 : gram (coeff f 3 0) (coeff f 3 1) = 0 := by
  rw [(z_12 h)]
  simp [gram]

private theorem d_12_14 : gram (coeff f 3 0) (coeff f 3 2) = 0 := by
  rw [(z_12 h)]
  simp [gram]

private theorem d_12_15 : gram (coeff f 3 0) (coeff f 3 3) = 0 := by
  rw [(z_12 h)]
  simp [gram]

private theorem d_13_14 : gram (coeff f 3 1) (coeff f 3 2) = 0 := by
  have hx := gram_row h 3 1 2
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx]

private theorem d_13_15 : gram (coeff f 3 1) (coeff f 3 3) = 0 := by
  have hx := gram_row h 3 1 3
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx]

private theorem d_14_15 : gram (coeff f 3 2) (coeff f 3 3) = 0 := by
  have hx := gram_row h 3 2 3
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx]

private theorem d_3_8 : gram (coeff f 0 3) (coeff f 2 0) = 0 := by
  have hx := gram_rect h 0 2 0 3
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx,(d_0_11 h)]

private theorem d_3_9 : gram (coeff f 0 3) (coeff f 2 1) = 0 := by
  have hx := gram_rect h 0 2 1 3
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx,(d_1_11 h)]

private theorem d_3_10 : gram (coeff f 0 3) (coeff f 2 2) = 0 := by
  have hx := gram_rect h 0 2 2 3
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx,(d_2_11 h)]

private theorem d_0_13 : gram (coeff f 0 0) (coeff f 3 1) = 0 := by
  have hx := gram_rect h 0 3 0 1
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx,(d_1_12 h)]

private theorem d_0_14 : gram (coeff f 0 0) (coeff f 3 2) = 0 := by
  have hx := gram_rect h 0 3 0 2
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx,(d_2_12 h)]

private theorem d_0_15 : gram (coeff f 0 0) (coeff f 3 3) = 0 := by
  have hx := gram_rect h 0 3 0 3
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx,(d_3_12 h)]

private theorem d_7_8 : gram (coeff f 1 3) (coeff f 2 0) = 0 := by
  have hx := gram_rect h 1 2 0 3
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx,(d_4_11 h)]

private theorem d_7_9 : gram (coeff f 1 3) (coeff f 2 1) = 1 := by
  have hx := gram_rect h 1 2 1 3
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx,(d_5_11 h)]

private theorem e_7_9 : (coeff f 1 3) = (coeff f 2 1) :=
  gram_one_eq (n_7 h) (n_9 h) (d_7_9 h)

private theorem d_7_10 : gram (coeff f 1 3) (coeff f 2 2) = 0 := by
  have hx := gram_rect h 1 2 2 3
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx,(d_6_11 h)]

private theorem d_4_13 : gram (coeff f 1 0) (coeff f 3 1) = 0 := by
  have hx := gram_rect h 1 3 0 1
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx,(d_5_12 h)]

private theorem d_4_14 : gram (coeff f 1 0) (coeff f 3 2) = 0 := by
  have hx := gram_rect h 1 3 0 2
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx,(d_6_12 h)]

private theorem d_4_15 : gram (coeff f 1 0) (coeff f 3 3) = 0 := by
  have hx := gram_rect h 1 3 0 3
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx,(d_7_12 h)]

private theorem d_8_13 : gram (coeff f 2 0) (coeff f 3 1) = 0 := by
  have hx := gram_rect h 2 3 0 1
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx,(d_9_12 h)]

private theorem d_8_14 : gram (coeff f 2 0) (coeff f 3 2) = 0 := by
  have hx := gram_rect h 2 3 0 2
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx,(d_10_12 h)]

private theorem d_8_15 : gram (coeff f 2 0) (coeff f 3 3) = 0 := by
  have hx := gram_rect h 2 3 0 3
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx,(d_11_12 h)]

private theorem d_9_15 : gram (coeff f 2 1) (coeff f 3 3) = 0 := by
  have hx := gram_rect h 2 3 1 3
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx,(d_11_13 h)]

private theorem d_10_15 : gram (coeff f 2 2) (coeff f 3 3) = 0 := by
  have hx := gram_rect h 2 3 2 3
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx,(d_11_14 h)]

private theorem d_2_5 : gram (coeff f 0 2) (coeff f 1 1) = 0 := by
  rw [(e_1_2 h).symm]
  exact (d_1_5 h)

private theorem d_1_6 : gram (coeff f 0 1) (coeff f 1 2) = 0 := by
  rw [(e_1_2 h)]
  exact (d_2_6 h)

private theorem d_2_9 : gram (coeff f 0 2) (coeff f 2 1) = 0 := by
  rw [(e_1_2 h).symm]
  exact (d_1_9 h)

private theorem d_1_10 : gram (coeff f 0 1) (coeff f 2 2) = 0 := by
  rw [(e_1_2 h)]
  exact (d_2_10 h)

private theorem d_2_13 : gram (coeff f 0 2) (coeff f 3 1) = 0 := by
  rw [(e_1_2 h).symm]
  exact (d_1_13 h)

private theorem d_1_14 : gram (coeff f 0 1) (coeff f 3 2) = 0 := by
  rw [(e_1_2 h)]
  exact (d_2_14 h)

private theorem d_1_7 : gram (coeff f 0 1) (coeff f 1 3) = 0 := by
  rw [(e_7_9 h)]
  exact (d_1_9 h)

private theorem d_2_7 : gram (coeff f 0 2) (coeff f 1 3) = 0 := by
  rw [(e_7_9 h)]
  exact (d_2_9 h)

private theorem d_4_9 : gram (coeff f 1 0) (coeff f 2 1) = 0 := by
  rw [(e_7_9 h).symm]
  exact (d_4_7 h)

private theorem d_6_9 : gram (coeff f 1 2) (coeff f 2 1) = 0 := by
  rw [(e_7_9 h).symm]
  exact (d_6_7 h)

private theorem d_7_13 : gram (coeff f 1 3) (coeff f 3 1) = 0 := by
  rw [(e_7_9 h)]
  exact (d_9_13 h)

private theorem d_3_5 : gram (coeff f 0 3) (coeff f 1 1) = 0 := by
  have hx := gram_rect h 0 1 1 3
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx,(d_1_7 h)]

private theorem d_3_6 : gram (coeff f 0 3) (coeff f 1 2) = 1 := by
  have hx := gram_rect h 0 1 2 3
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx,(d_2_7 h)]

private theorem e_3_6 : (coeff f 0 3) = (coeff f 1 2) :=
  gram_one_eq (n_3 h) (n_6 h) (d_3_6 h)

private theorem d_5_8 : gram (coeff f 1 1) (coeff f 2 0) = 0 := by
  have hx := gram_rect h 1 2 0 1
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx,(d_4_9 h)]

private theorem d_5_10 : gram (coeff f 1 1) (coeff f 2 2) = 0 := by
  have hx := gram_rect h 1 2 1 2
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx,(d_6_9 h)]

private theorem d_5_15 : gram (coeff f 1 1) (coeff f 3 3) = 0 := by
  have hx := gram_rect h 1 3 1 3
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx,(d_7_13 h)]

private theorem d_0_6 : gram (coeff f 0 0) (coeff f 1 2) = 0 := by
  rw [(e_3_6 h).symm]
  exact (d_0_3 h)

private theorem d_3_4 : gram (coeff f 0 3) (coeff f 1 0) = 0 := by
  rw [(e_3_6 h)]
  rw [gram_comm]
  exact (d_4_6 h)

private theorem d_6_8 : gram (coeff f 1 2) (coeff f 2 0) = 0 := by
  rw [(e_3_6 h).symm]
  exact (d_3_8 h)

private theorem d_3_14 : gram (coeff f 0 3) (coeff f 3 2) = 0 := by
  rw [(e_3_6 h)]
  exact (d_6_14 h)

private theorem d_6_15 : gram (coeff f 1 2) (coeff f 3 3) = 0 := by
  rw [(e_3_6 h).symm]
  exact (d_3_15 h)

private theorem d_2_4 : gram (coeff f 0 2) (coeff f 1 0) = 0 := by
  have hx := gram_rect h 0 1 0 2
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx,(d_0_6 h)]

private theorem d_0_7 : gram (coeff f 0 0) (coeff f 1 3) = 0 := by
  have hx := gram_rect h 0 1 0 3
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx,(d_3_4 h)]

private theorem d_2_15 : gram (coeff f 0 2) (coeff f 3 3) = 0 := by
  have hx := gram_rect h 0 3 2 3
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx,(d_3_14 h)]

private theorem d_4_10 : gram (coeff f 1 0) (coeff f 2 2) = 0 := by
  have hx := gram_rect h 1 2 0 2
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx,(d_6_8 h)]

private theorem d_7_14 : gram (coeff f 1 3) (coeff f 3 2) = 0 := by
  have hx := gram_rect h 1 3 2 3
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx,(d_6_15 h)]

private theorem d_1_4 : gram (coeff f 0 1) (coeff f 1 0) = 0 := by
  rw [(e_1_2 h)]
  exact (d_2_4 h)

private theorem d_1_15 : gram (coeff f 0 1) (coeff f 3 3) = 0 := by
  rw [(e_1_2 h)]
  exact (d_2_15 h)

private theorem d_0_9 : gram (coeff f 0 0) (coeff f 2 1) = 0 := by
  rw [(e_7_9 h).symm]
  exact (d_0_7 h)

private theorem d_9_14 : gram (coeff f 2 1) (coeff f 3 2) = 0 := by
  rw [(e_7_9 h).symm]
  exact (d_7_14 h)

private theorem d_0_5 : gram (coeff f 0 0) (coeff f 1 1) = 0 := by
  have hx := gram_rect h 0 1 0 1
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx,(d_1_4 h)]

private theorem d_1_8 : gram (coeff f 0 1) (coeff f 2 0) = 0 := by
  have hx := gram_rect h 0 2 0 1
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx,(d_0_9 h)]

private theorem d_3_13 : gram (coeff f 0 3) (coeff f 3 1) = 0 := by
  have hx := gram_rect h 0 3 1 3
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx,(d_1_15 h)]

private theorem d_10_13 : gram (coeff f 2 2) (coeff f 3 1) = 0 := by
  have hx := gram_rect h 2 3 1 2
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx,(d_9_14 h)]

private theorem d_2_8 : gram (coeff f 0 2) (coeff f 2 0) = 0 := by
  rw [(e_1_2 h).symm]
  exact (d_1_8 h)

private theorem d_6_13 : gram (coeff f 1 2) (coeff f 3 1) = 0 := by
  rw [(e_3_6 h).symm]
  exact (d_3_13 h)

private theorem d_0_10 : gram (coeff f 0 0) (coeff f 2 2) = 0 := by
  have hx := gram_rect h 0 2 0 2
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx,(d_2_8 h)]

private theorem d_5_14 : gram (coeff f 1 1) (coeff f 3 2) = 0 := by
  have hx := gram_rect h 1 3 1 2
  norm_num [elevenSquareForm, basis, Pi.single_apply] at hx
  linarith only [hx,(d_6_13 h)]

theorem elevenSquareForm_rank_lower : 11 ≤ r := by
  let w : Fin 11 → Fin r → ℝ := ![(coeff f 0 0), (coeff f 0 1), (coeff f 0 3), (coeff f 1 0), (coeff f 1 1), (coeff f 1 3), (coeff f 2 0), (coeff f 2 2), (coeff f 3 1), (coeff f 3 2), (coeff f 3 3)]
  apply card_le_of_gram w
  intro i j
  fin_cases i <;> fin_cases j
  · exact n_0 h
  · exact d_0_1 h
  · exact d_0_3 h
  · exact d_0_4 h
  · exact d_0_5 h
  · exact d_0_7 h
  · exact d_0_8 h
  · exact d_0_10 h
  · exact d_0_13 h
  · exact d_0_14 h
  · exact d_0_15 h
  · exact (gram_comm _ _).trans (d_0_1 h)
  · exact n_1 h
  · exact d_1_3 h
  · exact d_1_4 h
  · exact d_1_5 h
  · exact d_1_7 h
  · exact d_1_8 h
  · exact d_1_10 h
  · exact d_1_13 h
  · exact d_1_14 h
  · exact d_1_15 h
  · exact (gram_comm _ _).trans (d_0_3 h)
  · exact (gram_comm _ _).trans (d_1_3 h)
  · exact n_3 h
  · exact d_3_4 h
  · exact d_3_5 h
  · exact d_3_7 h
  · exact d_3_8 h
  · exact d_3_10 h
  · exact d_3_13 h
  · exact d_3_14 h
  · exact d_3_15 h
  · exact (gram_comm _ _).trans (d_0_4 h)
  · exact (gram_comm _ _).trans (d_1_4 h)
  · exact (gram_comm _ _).trans (d_3_4 h)
  · exact n_4 h
  · exact d_4_5 h
  · exact d_4_7 h
  · exact d_4_8 h
  · exact d_4_10 h
  · exact d_4_13 h
  · exact d_4_14 h
  · exact d_4_15 h
  · exact (gram_comm _ _).trans (d_0_5 h)
  · exact (gram_comm _ _).trans (d_1_5 h)
  · exact (gram_comm _ _).trans (d_3_5 h)
  · exact (gram_comm _ _).trans (d_4_5 h)
  · exact n_5 h
  · exact d_5_7 h
  · exact d_5_8 h
  · exact d_5_10 h
  · exact d_5_13 h
  · exact d_5_14 h
  · exact d_5_15 h
  · exact (gram_comm _ _).trans (d_0_7 h)
  · exact (gram_comm _ _).trans (d_1_7 h)
  · exact (gram_comm _ _).trans (d_3_7 h)
  · exact (gram_comm _ _).trans (d_4_7 h)
  · exact (gram_comm _ _).trans (d_5_7 h)
  · exact n_7 h
  · exact d_7_8 h
  · exact d_7_10 h
  · exact d_7_13 h
  · exact d_7_14 h
  · exact d_7_15 h
  · exact (gram_comm _ _).trans (d_0_8 h)
  · exact (gram_comm _ _).trans (d_1_8 h)
  · exact (gram_comm _ _).trans (d_3_8 h)
  · exact (gram_comm _ _).trans (d_4_8 h)
  · exact (gram_comm _ _).trans (d_5_8 h)
  · exact (gram_comm _ _).trans (d_7_8 h)
  · exact n_8 h
  · exact d_8_10 h
  · exact d_8_13 h
  · exact d_8_14 h
  · exact d_8_15 h
  · exact (gram_comm _ _).trans (d_0_10 h)
  · exact (gram_comm _ _).trans (d_1_10 h)
  · exact (gram_comm _ _).trans (d_3_10 h)
  · exact (gram_comm _ _).trans (d_4_10 h)
  · exact (gram_comm _ _).trans (d_5_10 h)
  · exact (gram_comm _ _).trans (d_7_10 h)
  · exact (gram_comm _ _).trans (d_8_10 h)
  · exact n_10 h
  · exact d_10_13 h
  · exact d_10_14 h
  · exact d_10_15 h
  · exact (gram_comm _ _).trans (d_0_13 h)
  · exact (gram_comm _ _).trans (d_1_13 h)
  · exact (gram_comm _ _).trans (d_3_13 h)
  · exact (gram_comm _ _).trans (d_4_13 h)
  · exact (gram_comm _ _).trans (d_5_13 h)
  · exact (gram_comm _ _).trans (d_7_13 h)
  · exact (gram_comm _ _).trans (d_8_13 h)
  · exact (gram_comm _ _).trans (d_10_13 h)
  · exact n_13 h
  · exact d_13_14 h
  · exact d_13_15 h
  · exact (gram_comm _ _).trans (d_0_14 h)
  · exact (gram_comm _ _).trans (d_1_14 h)
  · exact (gram_comm _ _).trans (d_3_14 h)
  · exact (gram_comm _ _).trans (d_4_14 h)
  · exact (gram_comm _ _).trans (d_5_14 h)
  · exact (gram_comm _ _).trans (d_7_14 h)
  · exact (gram_comm _ _).trans (d_8_14 h)
  · exact (gram_comm _ _).trans (d_10_14 h)
  · exact (gram_comm _ _).trans (d_13_14 h)
  · exact n_14 h
  · exact d_14_15 h
  · exact (gram_comm _ _).trans (d_0_15 h)
  · exact (gram_comm _ _).trans (d_1_15 h)
  · exact (gram_comm _ _).trans (d_3_15 h)
  · exact (gram_comm _ _).trans (d_4_15 h)
  · exact (gram_comm _ _).trans (d_5_15 h)
  · exact (gram_comm _ _).trans (d_7_15 h)
  · exact (gram_comm _ _).trans (d_8_15 h)
  · exact (gram_comm _ _).trans (d_10_15 h)
  · exact (gram_comm _ _).trans (d_13_15 h)
  · exact (gram_comm _ _).trans (d_14_15 h)
  · exact n_15 h

end

end XuYan
