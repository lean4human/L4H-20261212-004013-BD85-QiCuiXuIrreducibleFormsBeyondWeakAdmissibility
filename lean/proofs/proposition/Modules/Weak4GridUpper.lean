import Weak4GridAllowed
import Weak4SortRows

namespace XuYan

private theorem code_pair_mem (p : Cell4) (e : Edge4) :
    pairMem (codeCell p) (codeEdge e) = true ↔ p ∈ gridHalves e := by
  simp [pairMem,gridHalves]

private theorem code_matched_of_halves (e f : Edge4) (hn : gridNondegenerate f)
    (h : gridHalves f = gridOpposite e) : pairMatches (opposite (codeEdge e)) (codeEdge f) = true := by
  have h1 : f.1 ∈ gridOpposite e := h ▸ (by simp [gridHalves] : f.1 ∈ gridHalves f)
  have h2 : f.2 ∈ gridOpposite e := h ▸ (by simp [gridHalves] : f.2 ∈ gridHalves f)
  simp only [gridOpposite,Finset.mem_insert,Finset.mem_singleton] at h1 h2
  rcases h1 with ha|ha <;> rcases h2 with hb|hb
  · exact (hn.1 (congrArg Prod.fst (ha.trans hb.symm))).elim
  · simp [pairMatches,code_opposite_first,code_opposite_second,ha,hb]
  · simp [pairMatches,code_opposite_first,code_opposite_second,ha,hb]
  · exact (hn.1 (congrArg Prod.fst (ha.trans hb.symm))).elim

private theorem code_dep (G : Grid4) (e f : Edge4) (he : e ∈ G.2) (hf : f ∈ G.2) (hne : e ≠ f)
    (h : dependency (cellList (holeSet (encodeOne G) (encodeTwo G))) (codeEdge e) (codeEdge f) = true) :
    gridDependency G e f := by
  simp only [dependency,Bool.and_eq_true,Bool.or_eq_true_iff,Bool.not_eq_true',code_nondegenerate,
    code_opposite_first,code_opposite_second,code_pair_mem] at h
  obtain ⟨⟨⟨⟨⟨h1,h2⟩,hm⟩,ho1⟩,ho2⟩,hi⟩ := h
  refine ⟨he,hf,h1,h2,hne,?_,?_,?_⟩
  · intro hbad
    have hs := code_matched_of_halves e f h2 hbad
    rw [hm] at hs
    contradiction
  · intro c hc
    simp only [gridOpposite, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl|rfl
    · by_contra hn
      have ht := (code_hole ..).mpr hn
      rw [ho1] at ht
      contradiction
    · by_contra hn
      have ht := (code_hole ..).mpr hn
      rw [ho2] at ht
      contradiction
  · rcases hi with hi|hi
    · exact ⟨(e.1.1,e.2.2),hi,Finset.mem_insert_self _ _⟩
    · exact ⟨(e.2.1,e.1.2),hi,by simp [gridOpposite]⟩

private theorem no_two_cycle (G : Grid4) (hn : gridNoCycle G) {e f : Edge4}
    (h1 : gridDependency G e f) (h2 : gridDependency G f e) : False := by
  let cs : Fin 2 → Edge4 := ![e,f]
  have hneq : e ≠ f := h1.2.2.2.2.1
  have hinj : Function.Injective cs := by
    intro i j hc
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hneq hc).elim
    · exact (hneq hc.symm).elim
    · rfl
  refine hn ⟨2,cs,le_rfl,hinj,?_⟩
  intro i
  fin_cases i
  · exact h1
  · exact h2

private theorem gridUpperNormalized (G : Grid4) (hnormal : normalizedFirstRow G) (hs : gridSimple G) (hc : gridNoFour G)
    (hd : gridNoCycle G) (hl : ¬ gridLocalBad G) (hw : ¬ gridCrossOneBad G)
    (h12 : rowMask (encodeOne G) 1 ≤ rowMask (encodeOne G) 2)
    (h23 : rowMask (encodeOne G) 2 ≤ rowMask (encodeOne G) 3) :
    G.1.card + G.2.card < 11 := by
  have hcompat : ∀ e ∈ encodeTwo G, ∀ f ∈ encodeTwo G, e ≠ f →
      compatible (cellList (holeSet (encodeOne G) (encodeTwo G))) e f = true := by
    intro e he f hf hne
    obtain ⟨a,rfl⟩ := codeEdge.surjective e
    obtain ⟨b,rfl⟩ := codeEdge.surjective f
    have ha := (codeEdge_mem ..).mp he
    have hb := (codeEdge_mem ..).mp hf
    have hne' : a ≠ b := fun h => hne (congrArg codeEdge h)
    simp only [compatible,Bool.not_eq_true']
    cases hboth : dependency (cellList (holeSet (encodeOne G) (encodeTwo G))) (codeEdge a) (codeEdge b) &&
        dependency (cellList (holeSet (encodeOne G) (encodeTwo G))) (codeEdge b) (codeEdge a)
    · rfl
    · simp only [Bool.and_eq_true] at hboth
      exact (no_two_cycle G hd
        (code_dep G a b ha hb hne' hboth.1) (code_dep G b a hb ha hne'.symm hboth.2)).elim
  obtain ⟨b,hb,hmask⟩ := hnormal
  have hfirst : firstRow b =
      ((List.finRange 4).filter (fun j => decide (cell 0 j ∈ encodeOne G))).map (cell 0) := by
    rw [firstRow_mask, ← hmask]
    congr 1
    apply List.filter_congr
    intro j _
    simp [gridNeighbors, ← codeCell_pair]
  have h := weak_four_upper (encodeOne G) (encodeTwo G) (code_simple G hs) (code_noFour G hc)
    b hb hfirst h12 h23 (code_allowed G hl hw) hcompat
  simpa [encodeOne,encodeTwo] using h

theorem gridUpper (G : Grid4) (hs : gridSimple G) (hc : gridNoFour G)
    (hd : gridNoCycle G) (hl : ¬ gridLocalBad G) (hw : ¬ gridCrossOneBad G) :
    G.1.card + G.2.card < 11 := by
  by_contra hn
  have hcount := Finset.card_le_univ (occupied (encodeOne G) (encodeTwo G))
  rw [occupied_card (code_simple G hs)] at hcount
  simp only [encodeOne, encodeTwo, Finset.card_map, Fintype.card_fin] at hcount
  have h6 : 6 ≤ G.1.card := by omega
  obtain ⟨r,c,h⟩ := normalize_grid G h6
  let H := relabel r c G
  obtain ⟨s,hnormal,h12,h23⟩ := sort_other_rows H h
  let K := relabel s (Equiv.refl _) H
  have hh := gridUpperNormalized K hnormal
    (simple_relabel s _ H (simple_relabel r c G hs))
    (noFour_relabel s _ H (noFour_relabel r c G hc))
    (noCycle_relabel s _ H (noCycle_relabel r c G hd))
    (localBad_relabel s _ H (localBad_relabel r c G hl))
    (crossBad_relabel s _ H (crossBad_relabel r c G hw)) h12 h23
  exact hn (by simpa [K,H,relabel] using hh)

theorem witness_cross_bad : gridCrossOneBad (witnessOne,witnessTwo) := by
  refine ⟨(3,3),by decide,((0,1),(0,2)),by decide,by simp [gridVertexDisjoint, gridHalves],?_⟩
  intro q hq
  rcases (mem_cross_cells ..).mp hq with rfl|rfl|rfl|rfl
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inr ⟨((0,3),(1,2)),by decide,by decide⟩
  · exact Or.inr ⟨((0,3),(1,2)),by decide,by decide⟩

end XuYan
