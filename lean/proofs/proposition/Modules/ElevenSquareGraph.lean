import ElevenSquareWitness

open scoped BigOperators

namespace XuYan

abbrev Cell4 := Fin 4 × Fin 4
abbrev Edge4 := Cell4 × Cell4

def witnessOne : Finset Cell4 :=
  {(0,0),(1,0),(1,1),(2,0),(2,2),(3,1),(3,2),(3,3)}

def witnessTwo : Finset Edge4 :=
  {((0,1),(0,2)),((0,3),(1,2)),((1,3),(2,1))}

noncomputable def cellForm (i j : Fin 4) : Bilinear 4 4 :=
  (LinearMap.proj i).smulRight (LinearMap.proj j)

private theorem cellForm_apply (i j : Fin 4) (x y : Fin 4 → ℝ) :
    cellForm i j x y = x i * y j := by
  simp [cellForm, smul_eq_mul]

theorem elevenSquareForm_rank_upper :
    ∃ f : Fin 11 → Bilinear 4 4, ∀ x y, elevenSquareForm x y = ∑ a, (f a x y)^2 := by
  refine ⟨![cellForm 0 0, cellForm 1 0, cellForm 1 1, cellForm 2 0,
    cellForm 2 2, cellForm 3 1, cellForm 3 2, cellForm 3 3,
    cellForm 0 1 + cellForm 0 2, cellForm 0 3 + cellForm 1 2,
    cellForm 1 3 + cellForm 2 1], ?_⟩
  intro x y
  simp [elevenSquareForm, Fin.sum_univ_succ, LinearMap.add_apply, cellForm_apply]
  ring

theorem witness_form (x y : Fin 4 → ℝ) :
    witnessOne.sum (fun c => (x c.1 * y c.2)^2) +
      witnessTwo.sum (fun e => (x e.1.1 * y e.1.2 + x e.2.1 * y e.2.2)^2) =
    elevenSquareForm x y := by
  norm_num [witnessOne, witnessTwo, elevenSquareForm, Finset.sum_insert]
  ring

theorem witness_simple :
    (∀ e ∈ witnessTwo, e.1 ≠ e.2 ∧ Disjoint {e.1,e.2} witnessOne) ∧
    ∀ e ∈ witnessTwo, ∀ f ∈ witnessTwo, e ≠ f → Disjoint ({e.1,e.2} : Finset Cell4) {f.1,f.2} := by
  constructor
  · intro e he
    norm_num only [witnessTwo, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> decide
  · intro e he f hf hne
    norm_num only [witnessTwo, Finset.mem_insert, Finset.mem_singleton] at he hf
    rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl
    all_goals first | exact (hne rfl).elim | decide

theorem witness_noFour :
    ∀ i k : Fin 4, ∀ j l : Fin 4, i ≠ k → j ≠ l →
      ¬ ((i,j) ∈ witnessOne ∧ (i,l) ∈ witnessOne ∧ (k,j) ∈ witnessOne ∧ (k,l) ∈ witnessOne) := by
  decide

end XuYan
