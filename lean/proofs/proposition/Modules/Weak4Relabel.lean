import Weak4GridBridge

namespace XuYan

abbrev ColumnPerm := Equiv.Perm (Fin 4)

def cellPerm (r c : ColumnPerm) : Cell4 ≃ Cell4 :=
  Equiv.prodCongr r c

def edgePerm (r c : ColumnPerm) : Edge4 ≃ Edge4 :=
  Equiv.prodCongr (cellPerm r c) (cellPerm r c)

def relabel (r c : ColumnPerm) (G : Grid4) : Grid4 :=
  (G.1.map (cellPerm r c).toEmbedding, G.2.map (edgePerm r c).toEmbedding)

theorem relabel_one (r c : ColumnPerm) (G : Grid4) (p : Cell4) :
    cellPerm r c p ∈ (relabel r c G).1 ↔ p ∈ G.1 := by simp [relabel]

theorem relabel_two (r c : ColumnPerm) (G : Grid4) (e : Edge4) :
    edgePerm r c e ∈ (relabel r c G).2 ↔ e ∈ G.2 := by simp [relabel]

theorem row_of_cellPerm (r c : ColumnPerm) (p : Cell4) :
    (cellPerm r c p).1 = r p.1 := rfl

theorem col_of_cellPerm (r c : ColumnPerm) (p : Cell4) :
    (cellPerm r c p).2 = c p.2 := rfl

@[simp] theorem relabel_halves (r c : ColumnPerm) (e : Edge4) :
    gridHalves (edgePerm r c e) = (gridHalves e).map (cellPerm r c).toEmbedding := by
  simp [gridHalves,edgePerm]

@[simp] theorem relabel_opposite (r c : ColumnPerm) (e : Edge4) :
    gridOpposite (edgePerm r c e) = (gridOpposite e).map (cellPerm r c).toEmbedding := by
  simp [gridOpposite,edgePerm,cellPerm]

@[simp] theorem relabel_nondeg (r c : ColumnPerm) (e : Edge4) :
    gridNondegenerate (edgePerm r c e) ↔ gridNondegenerate e := by
  simp [gridNondegenerate,edgePerm,cellPerm]

theorem occupied_relabel (r c : ColumnPerm) (G : Grid4) (p : Cell4) :
    gridOccupied (relabel r c G) (cellPerm r c p) ↔ gridOccupied G p := by
  simp only [gridOccupied,relabel_one]
  apply or_congr_right
  constructor
  · rintro ⟨e,he,hp⟩
    obtain ⟨f,rfl⟩ := (edgePerm r c).surjective e
    exact ⟨f,(relabel_two ..).mp he, by simpa using hp⟩
  · rintro ⟨e,he,hp⟩
    exact ⟨edgePerm r c e,(relabel_two ..).mpr he, by simpa⟩

theorem simple_relabel (r c : ColumnPerm) (G : Grid4) (h : gridSimple G) :
    gridSimple (relabel r c G) := by
  constructor
  · intro e he
    obtain ⟨f,rfl⟩ := (edgePerm r c).surjective e
    obtain ⟨hh,hs⟩ := h.1 f ((relabel_two ..).mp he)
    refine ⟨(cellPerm r c).injective.ne hh,?_⟩
    rw [relabel_halves]
    exact (Finset.disjoint_map _).mpr hs
  · intro e he f hf hne
    obtain ⟨x,rfl⟩ := (edgePerm r c).surjective e
    obtain ⟨y,rfl⟩ := (edgePerm r c).surjective f
    rw [relabel_halves,relabel_halves]
    exact (Finset.disjoint_map _).mpr
      (h.2 x ((relabel_two ..).mp he) y ((relabel_two ..).mp hf)
        (fun heq => hne (congrArg (edgePerm r c) heq)))

theorem noFour_relabel (r c : ColumnPerm) (G : Grid4) (h : gridNoFour G) :
    gridNoFour (relabel r c G) := by
  intro i k j l hik hjl hbox
  apply h (r.symm i) (r.symm k) (c.symm j) (c.symm l)
    (r.symm.injective.ne hik) (c.symm.injective.ne hjl)
  have he (a b : Fin 4) : (cellPerm r c) (r.symm a,c.symm b) = (a,b) := by
    simp [cellPerm]
  exact ⟨(relabel_one ..).mp (he _ _ ▸ hbox.1),
    (relabel_one ..).mp (he _ _ ▸ hbox.2.1),
    (relabel_one ..).mp (he _ _ ▸ hbox.2.2.1),(relabel_one ..).mp (he _ _ ▸ hbox.2.2.2)⟩

private theorem forall_mapped {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α ≃ β) (s : Finset α) (P : β → Prop) :
    (∀ y ∈ s.map f.toEmbedding, P y) ↔ ∀ x ∈ s, P (f x) := by
  simp only [Finset.mem_map]
  constructor
  · intro h x hx
    exact h _ ⟨x,hx,rfl⟩
  · intro h y hy
    obtain ⟨x,hx,rfl⟩ := hy
    exact h x hx

theorem localBad_relabel (r c : ColumnPerm) (G : Grid4) (h : ¬ gridLocalBad G) :
    ¬ gridLocalBad (relabel r c G) := by
  intro hbad
  obtain ⟨e,he,hn,ha⟩ := hbad
  obtain ⟨f,rfl⟩ := (edgePerm r c).surjective e
  apply h
  refine ⟨f,(relabel_two ..).mp he,(relabel_nondeg ..).mp hn,?_⟩
  intro p hp
  apply (relabel_one ..).mp
  rw [relabel_opposite] at ha
  exact (forall_mapped (cellPerm r c) _ _).mp ha p hp

theorem dep_of_relabel (r c : ColumnPerm) (G : Grid4) (e f : Edge4)
    (h : gridDependency (relabel r c G) (edgePerm r c e) (edgePerm r c f)) :
    gridDependency G e f := by
  obtain ⟨he,hf,hne,hnf,hd,hs,ho,hx⟩ := h
  refine ⟨(relabel_two ..).mp he,(relabel_two ..).mp hf,
    (relabel_nondeg ..).mp hne,(relabel_nondeg ..).mp hnf,(fun hh => hd (congrArg (edgePerm r c) hh)),
    ?_,?_,?_⟩
  · intro hsame
    apply hs
    rw [relabel_halves,relabel_opposite,hsame]
  · rw [relabel_opposite] at ho
    intro q hq
    exact (occupied_relabel ..).mp ((forall_mapped (cellPerm r c) _ _).mp ho q hq)
  · obtain ⟨q,ha,hb⟩ := hx
    obtain ⟨p,rfl⟩ := (cellPerm r c).surjective q
    exact ⟨p,by simpa using ha,by simpa using hb⟩

theorem noCycle_relabel (r c : ColumnPerm) (G : Grid4) (h : gridNoCycle G) :
    gridNoCycle (relabel r c G) := by
  rintro ⟨k,cs,hk,hinj,hdep⟩
  apply h
  refine ⟨k,(edgePerm r c).symm ∘ cs,hk,(edgePerm r c).symm.injective.comp hinj,?_⟩
  intro i
  apply dep_of_relabel r c
  simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hdep i


private theorem rowImage_relabel (r c : ColumnPerm) (A : Finset Cell4) :
    (A.map (cellPerm r c).toEmbedding).image Prod.fst = (A.image Prod.fst).map r.toEmbedding := by
  simp [Finset.map_eq_image,Finset.image_image,Function.comp_def,cellPerm]

private theorem colImage_relabel (r c : ColumnPerm) (A : Finset Cell4) :
    (A.map (cellPerm r c).toEmbedding).image Prod.snd = (A.image Prod.snd).map c.toEmbedding := by
  simp [Finset.map_eq_image,Finset.image_image,Function.comp_def,cellPerm]

theorem vertexDisjoint_relabel (r c : ColumnPerm) (A B : Finset Cell4) :
    gridVertexDisjoint (A.map (cellPerm r c).toEmbedding) (B.map (cellPerm r c).toEmbedding) ↔
      gridVertexDisjoint A B := by
  simp [gridVertexDisjoint,rowImage_relabel,colImage_relabel,Finset.disjoint_map]

theorem cross_relabel (r c : ColumnPerm) (A B : Finset Cell4) (p : Cell4) :
    cellPerm r c p ∈ gridCrossCells (A.map (cellPerm r c).toEmbedding)
      (B.map (cellPerm r c).toEmbedding) ↔ p ∈ gridCrossCells A B := by
  simp [gridCrossCells, rowImage_relabel, colImage_relabel,row_of_cellPerm,col_of_cellPerm]

theorem crossBad_relabel (r c : ColumnPerm) (G : Grid4) (h : ¬ gridCrossOneBad G) :
    ¬ gridCrossOneBad (relabel r c G) := by
  rintro ⟨p,hp,e,he,hd,ho⟩
  obtain ⟨q,rfl⟩ := (cellPerm r c).surjective p
  obtain ⟨f,rfl⟩ := (edgePerm r c).surjective e
  have hsingle : ({cellPerm r c q} : Finset Cell4) =
      ({q} : Finset Cell4).map (cellPerm r c).toEmbedding := by simp
  rw [hsingle,relabel_halves] at hd ho
  refine h ⟨q,(relabel_one ..).mp hp,f,(relabel_two ..).mp he,(vertexDisjoint_relabel ..).mp hd,?_⟩
  intro z hz
  exact (occupied_relabel ..).mp (ho _ ((cross_relabel ..).mpr hz))

end XuYan
