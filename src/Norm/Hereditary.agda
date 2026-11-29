-- Hereditary substitution model
module Norm.Hereditary where

{-# FOREIGN AGDA2HS

{-# LANGUAGE ImportQualifiedPost #-}
{-# LANGUAGE LambdaCase #-}

#-}

open import Utils

import Syntax as I
open import Nf.Common
open import Nf.Traditional
open import Nf.GenRen

open I.Vars

-- Eta-expansion
eta : TyNf Γ i A → Nes Δ Γ δ → Ne Δ (A I.[ δ ]T) t
    → Nf Δ (A I.[ δ ]T) t
eta (Π aᴺᶠ bᴺᶠ) δᴺᵉ tᴺᵉ =
  tr (λ □ → Nf _ _ □) (sym I.Πη)
     (lam (eta bᴺᶠ (δᴺᵉ ^ _)
     (app (tᴺᵉ [ wkGen NE ]Ne) (eta aᴺᶠ (δᴺᵉ ⁺ _) (var vz)))))
eta (Σ aᴺᶠ bᴺᶠ) δᴺᵉ tᴺᵉ =
  pair (bᴺᶠ [ δᴺᵉ ^ _ ]TyNf)
       (eta aᴺᶠ δᴺᵉ (fst tᴺᵉ))
       (eta bᴺᶠ (δᴺᵉ , NeItem (fst tᴺᵉ)) (snd tᴺᵉ))
eta (U i)       δᴺᵉ tᴺᵉ = Code (El tᴺᵉ)
eta (El uᴺᵉ)    δᴺᵉ tᴺᵉ = neEl (uᴺᵉ [ δᴺᵉ ]Ne) tᴺᵉ
eta (Lift aᴺᶠ)  δᴺᵉ tᴺᵉ = raise (eta aᴺᶠ δᴺᵉ (lower tᴺᵉ))

{-# COMPILE AGDA2HS eta #-}
