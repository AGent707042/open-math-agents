import FormalConjectures.ErdosProblems.«477»

/-! Uniqueness separates the elements of the additive complement modulo twice
the linear coefficient. Completing the square gives one bound for both signs
of the leading coefficient. -/

open Polynomial

theorem OMA.solution : type_of% @Erdos477.erdos_477.variants.degree_two_dvd_condition_b_ne_zero := by
  classical
  intro a b c ha hb _ F A
  by_contra! h
  have : NeZero (2*b).natAbs := ⟨by simp [hb]⟩
  have fin : A.Finite := by
    apply Set.Finite.of_finite_image (f := fun u : ℤ => (u : ZMod (2*b).natAbs)) (Set.toFinite _)
    intro u hu v hv e
    obtain ⟨k,hk⟩ := (Int.modEq_natAbs.mp ((ZMod.intCast_eq_intCast_iff ..).mp e)).dvd
    obtain ⟨p,_,hp⟩ := h (u + F.eval k)
    have h₁ := hp (u, _) ⟨⟨hu,⟨k,rfl⟩⟩,rfl⟩
    have h₂ := hp (v, _) ⟨⟨hv,⟨-k,rfl⟩⟩,by
      simp [F]
      linear_combination -hk⟩
    exact congrArg Prod.fst (h₁.trans h₂.symm)
  obtain ⟨L,hL⟩ := (fin.image (fun u => 4*a*(u+c)-b^2)).bddBelow
  obtain ⟨⟨u,v⟩,⟨⟨hu,⟨x,rfl⟩⟩,hz⟩,_⟩ := h (-a*(|L|+1))
  have hl := hL ⟨u,hu,rfl⟩
  simp [F] at hz
  have hs : 1 ≤ a*a := by have := mul_self_pos.mpr ha; omega
  nlinarith [congrArg (a * ·) hz, sq_nonneg (2*a*x+b), mul_le_mul_of_nonneg_right hs (abs_nonneg L), neg_abs_le L, abs_nonneg L]
