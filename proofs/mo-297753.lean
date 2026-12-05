import OMAStatements.S_mo_297753

-- Credit: @deetilya

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_297753.main := by
  intro X Y Z f g hf hsur h
  have : Smooth f := hf
  have : Surjective f := hsur
  have compatible {T : Scheme} (s t : T ⟶ X) (e : s ≫ f = t ≫ f) : s ≫ g = t ≫ g := by
    let l := pullback.lift s t e
    calc
      s ≫ g = l ≫ (pullback.fst f f ≫ g) := by
        rw [← Category.assoc, show l ≫ pullback.fst f f = s from pullback.lift_fst s t e]
      _ = l ≫ (pullback.snd f f ≫ g) := congrArg (l ≫ ·) h
      _ = t ≫ g := by
        rw [← Category.assoc, show l ≫ pullback.snd f f = t from pullback.lift_snd s t e]
  exact ⟨EffectiveEpi.desc f g compatible, EffectiveEpi.fac f g compatible,
    fun h' hh' => EffectiveEpi.uniq f g compatible h' hh'⟩
