import Line

namespace RectangleLinewise
open RectangleExact RectangleEnumeration RectangleResidual RectangleProduct RectangleAssembly
abbrev level := RectangleMatchings.level
def slice (V : Finset Cell) (d : ℤ) := V.filter (fun p => level p=d)

private theorem d_level (p : Cell) : level (dEdge p).2=level p := by
  simp [dEdge,level,RectangleMatchings.level]

theorem closed_slices (V : Finset Cell) :
    closed V ↔ ∀ d∈V.image level, closed (slice V d) := by
  constructor
  · intro h d _
    have S := diag_closed.mpr h
    let f : Mark := fun p => decide (level p=d)
    have sep : noCross (shots V) f := by
      intro e he
      have eq := ((mem_shots _ _).mp he).2
      have levelEq : level e.2=level e.1 := calc
        level e.2 = level (dEdge e.1).2 := congrArg (fun x : Edge=>level x.2) eq
        _ = _ := d_level _
      simp [f,levelEq]
    have p := separated_restrict S sep
    have boardEq : side V f=slice V d := by ext x; simp [side,slice,f]
    rw [← diagonal_solution_iff,←boardEq]
    exact ⟨_,p,fun _ he => ((mem_shots ..).mp (Finset.mem_filter.mp he).1).2⟩
  · intro hs
    let levels := V.image level
    let all := levels.biUnion (fun d => shots (slice V d))
    apply (diagonal_solution_iff _).mp
    refine ⟨all,⟨?_,?_⟩,?_⟩
    · intro e he
      obtain ⟨d,hd,hes⟩ := Finset.mem_biUnion.mp he
      obtain ⟨a,b,fw⟩ := (diag_closed.mpr (hs d hd)).1 e hes
      exact ⟨(Finset.mem_filter.mp a).1,(Finset.mem_filter.mp b).1,fw⟩
    · intro p hp
      have own : level p∈levels := Finset.mem_image.mpr ⟨p,hp,rfl⟩
      have loc := diag_closed.mpr (hs _ own)
      have pin : p∈slice V (level p) := Finset.mem_filter.mpr ⟨hp,rfl⟩
      obtain ⟨e,⟨he,t⟩,u⟩ := loc.2 p pin
      refine ⟨e,⟨Finset.mem_biUnion.mpr ⟨_,own,he⟩,t⟩,?_⟩
      rintro f ⟨sf,ft⟩
      obtain ⟨c,hc,hf⟩ := Finset.mem_biUnion.mp sf
      obtain ⟨x,y,_⟩ := (diag_closed.mpr (hs c hc)).1 f hf
      have ld : c=level p := by
        rcases ft with rfl|rfl
        · exact (Finset.mem_filter.mp x).2.symm
        · exact (Finset.mem_filter.mp y).2.symm
      exact u f ⟨ld ▸ hf,ft⟩
    · intro e he
      obtain ⟨_,_,hq⟩ := Finset.mem_biUnion.mp he
      exact ((mem_shots ..).mp hq).2

/-- The extension test is equivalent to independent one-dimensional tests
for every actual diagonal line. -/
theorem prescribed_linewise (V : Finset Cell) (A : Matching) :
   (∃! S : Matching, Physical V S ∧ straightSet S=A) ↔
     legal V A ∧ ∀ d∈(free V A).image level, closed (slice (free V A) d) := by
  rw [prescribed_iff,completable,closed_slices]

#print axioms closed_slices
#print axioms prescribed_linewise
end RectangleLinewise
