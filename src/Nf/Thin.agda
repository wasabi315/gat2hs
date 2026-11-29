-- Optimised (but still unique) encoding of thinnings (identity and single
-- weakening do not need access to the context at runtime)
module Nf.Thin where

{-# FOREIGN AGDA2HS

{-# LANGUAGE ImportQualifiedPost #-}
{-# LANGUAGE LambdaCase #-}

#-}

open import Utils

import Syntax as I
open import Nf.Common as Nf
open import Nf.Traditional as Nf

open I.Vars

data Thin' : (@0 Δ Γ : I.Ctx) (@0 δ : I.Sub Δ Γ) → Set where
  Wk'   : Thin' (Γ I.▷ A) Γ I.wk
  VsTh' : Thin' Δ Γ δ → (@0 A : I.Ty Δ i) → Thin' (Δ I.▷ A) Γ (δ I.⨾ I.wk)
  Lift' : Thin' Δ Γ δ → (@0 A : I.Ty Γ i)
          → Thin' (Δ I.▷ (A I.[ δ ]T)) (Γ I.▷ A) (δ I.^ A)
pattern wk'        = Wk'
pattern _⁺'_ δᵀʰ A = VsTh' δᵀʰ A
pattern _^'_ δᵀʰ A = Lift' δᵀʰ A

data Thin : (@0 Δ Γ : I.Ctx) (@0 δ : I.Sub Δ Γ) → Set where
  Id  : Thin Γ Γ I.id
  Wks : Thin' Δ Γ δ → Thin Δ Γ δ
pattern id      = Id
pattern wks δᵀʰ = Wks δᵀʰ

pattern wk = wks wk'

vsTh : Thin Δ Γ δ → (@0 A : I.Ty Δ i) → Thin (Δ I.▷ A) Γ (δ I.⨾ I.wk)
_⁺_ = vsTh
vsTh id        A = wk
vsTh (wks δᵀʰ) A = wks (δᵀʰ ⁺' A)

liftTh : Thin Δ Γ δ → (@0 A : I.Ty Γ i)
       → Thin (Δ I.▷ (A I.[ δ ]T)) (Γ I.▷ A) (δ I.^ A)
_^_ = liftTh
liftTh id        A = id
liftTh (wks δᵀʰ) A = wks (δᵀʰ ^' A)

thinVar : Var Γ A t → Thin Δ Γ δ → Var Δ (A I.[ δ ]T) (t I.[ δ ])
_[_]Var = thinVar
{-# INLINE _[_]Var #-}

thinVar x      id               = x
thinVar x      (wks wk')        = vs x
thinVar x      (wks (δᵀʰ ⁺' A)) = vs (x [ wks δᵀʰ ]Var)
thinVar vz     (wks (δᵀʰ ^' A)) = vz
thinVar (vs x) (wks (δᵀʰ ^' A)) = vs (x [ wks δᵀʰ ]Var)

thinNe   : Ne Γ A t → Thin Δ Γ δ → Ne Δ (A I.[ δ ]T) (t I.[ δ ])
thinNf   : Nf Γ A t → Thin Δ Γ δ → Nf Δ (A I.[ δ ]T) (t I.[ δ ])
thinTyNf : TyNf Γ i A → Thin Δ Γ δ → TyNf Δ i (A I.[ δ ]T)
_[_]Ne   = thinNe
{-# INLINE _[_]Ne #-}
_[_]Nf   = thinNf
{-# INLINE _[_]Nf #-}
_[_]TyNf = thinTyNf
{-# INLINE _[_]TyNf #-}

thinNe (var x)       δᵀʰ = var (x [ δᵀʰ ]Var)
thinNe (app tᴺᵉ uᴺᶠ) δᵀʰ = app (tᴺᵉ [ δᵀʰ ]Ne) (uᴺᶠ [ δᵀʰ ]Nf)
thinNe (fst tᴺᵉ)     δᵀʰ = fst (tᴺᵉ [ δᵀʰ ]Ne)
thinNe (snd tᴺᵉ)     δᵀʰ = snd (tᴺᵉ [ δᵀʰ ]Ne)
thinNe (lower tᴺᵉ)   δᵀʰ = lower (tᴺᵉ [ δᵀʰ ]Ne)

thinNf (neEl tᴺᵉ uᴺᵉ)     δᵀʰ = neEl (tᴺᵉ [ δᵀʰ ]Ne) (uᴺᵉ [ δᵀʰ ]Ne)
thinNf (lam tᴺᶠ)          δᵀʰ = lam (tᴺᶠ [ δᵀʰ ^ _ ]Nf)
thinNf (pair bᴺᶠ tᴺᶠ uᴺᶠ) δᵀʰ =
  pair (bᴺᶠ [ δᵀʰ ^ _ ]TyNf) (tᴺᶠ [ δᵀʰ ]Nf) (uᴺᶠ [ δᵀʰ ]Nf)
thinNf (Code aᴺᶠ)         δᵀʰ = Code (aᴺᶠ [ δᵀʰ ]TyNf)
thinNf (raise tᴺᶠ)        δᵀʰ = raise (tᴺᶠ [ δᵀʰ ]Nf)

thinTyNf (Π aᴺᶠ bᴺᶠ) δᵀʰ = Π (aᴺᶠ [ δᵀʰ ]TyNf) (bᴺᶠ [ δᵀʰ ^ _ ]TyNf)
thinTyNf (Σ aᴺᶠ bᴺᶠ) δᵀʰ = Σ (aᴺᶠ [ δᵀʰ ]TyNf) (bᴺᶠ [ δᵀʰ ^ _ ]TyNf)
thinTyNf (U i)       δᵀʰ = U i
thinTyNf (El tᴺᵉ)    δᵀʰ = El (tᴺᵉ [ δᵀʰ ]Ne)
thinTyNf (Lift aᴺᶠ)  δᵀʰ = Lift (aᴺᶠ [ δᵀʰ ]TyNf)

{-# COMPILE AGDA2HS Thin     #-}
{-# COMPILE AGDA2HS Thin'    #-}
{-# COMPILE AGDA2HS vsTh     #-}
{-# COMPILE AGDA2HS liftTh   #-}
{-# COMPILE AGDA2HS thinVar  #-}
{-# COMPILE AGDA2HS thinNe   #-}
{-# COMPILE AGDA2HS thinNf   #-}
{-# COMPILE AGDA2HS thinTyNf #-}

{-# COMPILE AGDA2HS _⁺_      inline #-}
{-# COMPILE AGDA2HS _^_      inline #-}
{-# COMPILE AGDA2HS _[_]Var  inline #-}
{-# COMPILE AGDA2HS _[_]Ne   inline #-}
{-# COMPILE AGDA2HS _[_]Nf   inline #-}
{-# COMPILE AGDA2HS _[_]TyNf inline #-}
