import Weak4Relabel

namespace XuYan

def gridNeighbors (G : Grid4) (i : Fin 4) : Finset (Fin 4) :=
  Finset.univ.filter fun j => (i,j) ∈ G.1

def maskNeighbors (b : Fin 16) : Finset (Fin 4) :=
  Finset.univ.filter fun j => b.val.testBit j.val

def normalizedFirstRow (G : Grid4) : Prop :=
  ∃ b : Fin 16, (b=3 ∨ b=7 ∨ b=15) ∧ gridNeighbors G 0 = maskNeighbors b

private theorem some_two_neighbors (G : Grid4) (h6 : 6 ≤ G.1.card) :
    ∃ i : Fin 4, 2 ≤ (gridNeighbors G i).card := by
  have hcard (i : Fin 4) :
      (gridNeighbors G i).card = (G.1.filter fun p => p.1 = i).card := by
    let emb : Fin 4 ↪ Cell4 := ⟨fun j => (i,j), fun _ _ h => congrArg Prod.snd h⟩
    have he : (gridNeighbors G i).map emb = G.1.filter fun p => p.1 = i := by
      ext p
      simp only [Finset.mem_map,Finset.mem_filter,gridNeighbors,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨j,hj,rfl⟩
        exact ⟨hj,rfl⟩
      · rintro ⟨hp,hi⟩
        refine ⟨p.2,?_,Prod.ext hi.symm rfl⟩
        rwa [← hi]
    rw [← he,Finset.card_map]
  have hsum : G.1.card = ∑ i : Fin 4, (gridNeighbors G i).card := by
    simp only [hcard]
    exact Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (fun _ _ => Finset.mem_univ _)
  by_contra! hn
  have hw : (∑ i : Fin 4, (gridNeighbors G i).card) ≤ ∑ _ : Fin 4, 1 :=
    Finset.sum_le_sum (fun i _ => by have hh := hn i; omega)
  have h4 : (∑ _ : Fin 4, 1 : ℕ) = 4 := by decide
  rw [← hsum,h4] at hw
  omega

private theorem normalize_columns (s : Finset (Fin 4)) (hs : 2 ≤ s.card) :
    ∃ (c : ColumnPerm) (b : Fin 16), (b=3 ∨ b=7 ∨ b=15) ∧
      s.map c.toEmbedding = maskNeighbors b := by
  have h : ∀ s : Finset (Fin 4), 2 ≤ s.card →
      ∃ (c : ColumnPerm) (b : Fin 16), (b=3 ∨ b=7 ∨ b=15) ∧
        s.map c.toEmbedding = maskNeighbors b := by decide +kernel
  exact h s hs

theorem normalize_grid (G : Grid4) (h6 : 6 ≤ G.1.card) :
    ∃ r c : ColumnPerm, normalizedFirstRow (relabel r c G) := by
  obtain ⟨i,hi⟩ := some_two_neighbors G h6
  obtain ⟨c,b,hb,he⟩ := normalize_columns (gridNeighbors G i) hi
  let r := Equiv.swap i 0
  refine ⟨r,c,b,hb,?_⟩
  rw [← he]
  ext j
  have ht : cellPerm r c (i,c.symm j) = (0,j) := by
    simp [cellPerm,r]
  simp only [gridNeighbors,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [← ht,relabel_one]
  change (i,c.symm j) ∈ G.1 ↔ j ∈ (gridNeighbors G i).map c.toEmbedding
  rw [← c.apply_symm_apply j,Finset.mem_map_equiv]
  simp [gridNeighbors]

theorem firstRow_mask (b : Fin 16) :
    firstRow b = ((List.finRange 4).filter (fun j => decide (j ∈ maskNeighbors b))).map (cell 0) := by
  have h : ∀ b : Fin 16, firstRow b =
      ((List.finRange 4).filter (fun j => decide (j ∈ maskNeighbors b))).map (cell 0) := by decide
  exact h b

end XuYan
