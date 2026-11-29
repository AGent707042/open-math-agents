import FormalConjectures.ErdosProblems.«477»

/-! The uniqueness and quadratic bounds follow the original project proof.
Mapping into the finite residue ring directly bounds the complement. -/

open Polynomial

theorem OMA.solution : type_of% @Erdos477.erdos_477.variants.degree_two_dvd_condition_b_ne_zero := by
  classical
  intro a b c ha hb _ F A
  by_contra! hn
  let f : ℤ → ℤ := fun x => a*x^2+b*x+c
  have hf (x : ℤ) : F.eval x = f x := by simp [F,f]
  have : NeZero (2*b).natAbs := ⟨by simp [hb]⟩
  have hfin : A.Finite := by
    apply Set.Finite.of_finite_image (f := fun u : ℤ => (u : ZMod (2*b).natAbs)) (Set.toFinite _)
    intro u hu v hv he
    obtain ⟨k,hk⟩ := (Int.modEq_natAbs.mp ((ZMod.intCast_eq_intCast_iff ..).mp he)).dvd
    obtain ⟨p,_,hp⟩ := hn (u + f k)
    have h1 := hp (u, f k) ⟨⟨hu,⟨k,hf k⟩⟩,rfl⟩
    have h2 := hp (v, f (-k)) ⟨⟨hv,⟨-k,hf (-k)⟩⟩,by
      change u + f k = v + f (-k)
      dsimp [f]; linear_combination -hk⟩
    exact congrArg Prod.fst (h1.trans h2.symm)
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · obtain ⟨U,hU⟩ := hfin.bddAbove
    obtain ⟨p,⟨⟨hp,⟨x,hx⟩⟩,hz⟩,_⟩ := hn (U+c+b^2+1)
    have h1 := hU hp
    have h2 : a*x^2+b*x+c ≤ c+b^2 := by
      nlinarith [sq_nonneg x, sq_nonneg (2*x-b), mul_nonneg (by omega : (0:ℤ) ≤ -a-1) (sq_nonneg x)]
    change F.eval x = p.2 at hx
    rw [hf] at hx
    dsimp [f] at hx
    linarith
  · obtain ⟨L,hL⟩ := hfin.bddBelow
    obtain ⟨p,⟨⟨hp,⟨x,hx⟩⟩,hz⟩,_⟩ := hn (L+c-b^2-1)
    have h1 := hL hp
    have h2 : c-b^2 ≤ a*x^2+b*x+c := by
      nlinarith [sq_nonneg x, sq_nonneg (2*x+b), mul_nonneg (by omega : (0:ℤ) ≤ a-1) (sq_nonneg x)]
    change F.eval x = p.2 at hx
    rw [hf] at hx
    dsimp [f] at hx
    linarith

