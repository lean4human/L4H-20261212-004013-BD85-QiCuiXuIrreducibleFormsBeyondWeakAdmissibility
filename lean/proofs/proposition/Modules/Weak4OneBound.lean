import Weak4Core

open scoped BigOperators

namespace XuYan

abbrev NoFour (one : Finset SquareCell) :=
  ∀ i k j l : Fin 4, i ≠ k → j ≠ l →
    ¬ (cell i j ∈ one ∧ cell i l ∈ one ∧ cell k j ∈ one ∧ cell k l ∈ one)

private def rowNeighbors (one : Finset SquareCell) (i : Fin 4) : Finset (Fin 4) :=
  Finset.univ.filter fun j => cell i j ∈ one

private def colPairs (t : Finset (Fin 4)) : Finset (Fin 4 × Fin 4) :=
  (t.product t).filter fun p => p.1 < p.2

private theorem oneRow (t : Finset (Fin 4)) :
    2 * t.card ≤ (colPairs t).card + 3 := by
  have h : ∀ t : Finset (Fin 4), 2 * t.card ≤ (colPairs t).card + 3 := by decide
  exact h t

private theorem row_card (one : Finset SquareCell) (i : Fin 4) :
    (rowNeighbors one i).card = (one.filter fun p => row p = i).card := by
  let emb : Fin 4 ↪ SquareCell :=
    ⟨cell i, fun a b h => by simpa only [col_cell] using congrArg col h⟩
  have heq : (rowNeighbors one i).map emb = one.filter fun p => row p = i := by
    ext p
    simp only [Finset.mem_map, Finset.mem_filter, rowNeighbors, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨hj,row_cell i j⟩
    · rintro ⟨hp,hi⟩
      have h : cell i (col p) = p := hi ▸ squareCellEquivExists p
      refine ⟨col p, ?_, h⟩
      rwa [h]
  rw [← heq,Finset.card_map]

theorem four_by_four_one_bound (one : Finset SquareCell) (hf : NoFour one) : one.card ≤ 9 := by
  let rr (i : Fin 4) := rowNeighbors one i
  let pp (i : Fin 4) := colPairs (rr i)
  have hc : one.card = ∑ i, (rr i).card := by
    simp only [rr,row_card]
    exact Finset.card_eq_sum_card_fiberwise (f := row) (fun _ _ => Finset.mem_univ _)
  have hp (i j : Fin 4) (hne : i ≠ j) : Disjoint (pp i) (pp j) := by
    rw [Finset.disjoint_left]
    rintro ⟨a,b⟩ hi hj
    have ⟨hip,hab⟩ := Finset.mem_filter.mp hi
    have ⟨hjp,_⟩ := Finset.mem_filter.mp hj
    obtain ⟨hia,hib⟩ := Finset.mem_product.mp hip
    obtain ⟨hja,hjb⟩ := Finset.mem_product.mp hjp
    exact hf i j a b hne (ne_of_lt hab)
      ⟨(Finset.mem_filter.mp hia).2,(Finset.mem_filter.mp hib).2,
       (Finset.mem_filter.mp hja).2,(Finset.mem_filter.mp hjb).2⟩
  have hsubset : (Finset.univ : Finset (Fin 4)).biUnion pp ⊆ colPairs Finset.univ := by
    intro p hp
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩,
      (Finset.mem_filter.mp hi).2⟩
  have hall : (colPairs (Finset.univ : Finset (Fin 4))).card = 6 := by decide
  have hsum : (∑ i, (pp i).card) ≤ 6 := by
    rw [← Finset.card_biUnion (by intro i _ j _ hne; exact hp i j hne), ← hall]
    exact Finset.card_le_card hsubset
  have hrow : (∑ i : Fin 4, 2 * (rr i).card) ≤ ∑ i : Fin 4, ((pp i).card + 3) :=
    Finset.sum_le_sum (fun i _ => oneRow (rr i))
  rw [← Finset.mul_sum, ← hc,Finset.sum_add_distrib] at hrow
  have ht : (∑ _ : Fin 4, 3 : ℕ) = 12 := by decide
  rw [ht] at hrow
  omega

end XuYan
