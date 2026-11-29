-- Renamings and neutral substitutions ("generalised renamings")
module Nf.GenRen where

{-# FOREIGN AGDA2HS

{-# LANGUAGE ImportQualifiedPost #-}
{-# LANGUAGE LambdaCase #-}

#-}

open import Utils

import Syntax as I
open import Nf.Common as Nf
open import Nf.Traditional as Nf

{-# FOREIGN AGDA2HS
import Prelude hiding ( lookup )
#-}

open I.Vars

data RenSort : Set where
  V   : RenSort
  NEV : (@0 q : RenSort) → @0 q ≡ V → RenSort

variable
  @0 q : RenSort

pattern NE = NEV V refl

data Item : @0 RenSort → (@0 Γ : I.Ctx) (@0 A : I.Ty Γ i) → @0 I.Tm Γ A
          → Set where
  VarItem : Var Γ A t → Item V Γ A t
  NeItem  : Ne Γ A t → Item NE Γ A t

ItemVar ItemNe : (@0 Γ : I.Ctx) (@0 A : I.Ty Γ i) → @0 I.Tm Γ A → Set
ItemVar = Item V
ItemNe  = Item NE

record GenRen (@0 q : RenSort) (@0 Δ Γ : I.Ctx) (@0 δ : I.Sub Δ Γ) : Set where
  no-eta-equality
  field
    lookup : Var Γ A t → Item q Δ (A I.[ δ ]T) (t I.[ δ ])
open GenRen public

Ren = GenRen V
Nes = GenRen NE

toNe : Item q Γ A t → Ne Γ A t
toNe (VarItem x)  = var x
toNe (NeItem tᴺᵉ) = tᴺᵉ

vzItem : (q : RenSort) → Item q (Γ I.▷ A) (A I.[ I.wk ]T) I.vz
vzItem V  = VarItem vz
vzItem NE = NeItem (var vz)

idGen : (q : RenSort) → GenRen q Γ Γ I.id
idGen V  = record { lookup = λ x → VarItem x }
idGen NE = record { lookup = λ x → NeItem (var x) }

renVar  : Var Γ A t → GenRen q Δ Γ δ → Item q Δ (A I.[ δ ]T) (t I.[ δ ])
renNe   : ∀ {q} → Ne Γ A t → GenRen q Δ Γ δ → Ne Δ (A I.[ δ ]T) (t I.[ δ ])
renNf   : ∀ {q} → Nf Γ A t → GenRen q Δ Γ δ → Nf Δ (A I.[ δ ]T) (t I.[ δ ])
renTyNf : ∀ {q} → TyNf Γ i A → GenRen q Δ Γ δ → TyNf Δ i (A I.[ δ ]T)
vsItem  : (@0 q : RenSort) → Item q Γ A t
        → Item q (Γ I.▷ B) (A I.[ I.wk ]T) (t I.[ I.wk ])
vsGen   : GenRen q Δ Γ δ → (@0 A : I.Ty Δ i)
        → GenRen q (Δ I.▷ A) Γ (δ I.⨾ I.wk)
wkGen   : (q : RenSort) → GenRen q (Γ I.▷ A) Γ I.wk
liftGen : ∀ {q} → GenRen q Δ Γ δ → (@0 A : I.Ty Γ i)
        → GenRen q (Δ I.▷ (A I.[ δ ]T)) (Γ I.▷ A) (δ I.^ A)
snocGen : GenRen q Δ Γ δ → Item q Δ (A I.[ δ ]T) t
        → GenRen q Δ (Γ I.▷ A) (δ I., t)

_,_ = snocGen
{-# INLINE _,_ #-}
_⁺_ = vsGen
{-# INLINE _⁺_ #-}
_^_ = liftGen
{-# INLINE _^_ #-}

_[_]Var  = renVar
{-# INLINE _[_]Var #-}
_[_]Ne   = renNe
{-# INLINE _[_]Ne #-}
_[_]Nf   = renNf
{-# INLINE _[_]Nf #-}
_[_]TyNf = renTyNf
{-# INLINE _[_]TyNf #-}

snocGen' : GenRen q Δ Γ δ → Item q Δ (A I.[ δ ]T) t
         → Var (Γ I.▷ A) B u
         → Item q Δ (B I.[ δ I., t ]T) (u I.[ δ I., t ])

snocGen' δᴿ i vz     = i
snocGen' δᴿ i (vs x) = δᴿ .lookup x

snocGen δᴿ i = record { lookup = λ x → snocGen' δᴿ i x }

liftGen δᴿ A = (δᴿ ⁺ _) , vzItem _

vsGen δ A = record {lookup = λ x → vsItem _ (δ .lookup x) }

wkGen q = idGen q ⁺ _

vsItem V   (VarItem x)  = VarItem (vs x)
vsItem NE  (NeItem tᴺᵉ) = NeItem (tᴺᵉ [ wkGen V ]Ne)

renVar x δᴿ = δᴿ .lookup x

renNe (var x)       δᴿ = toNe (x [ δᴿ ]Var)
renNe (app tᴺᵉ uᴺᶠ) δᴿ = app (tᴺᵉ [ δᴿ ]Ne) (uᴺᶠ [ δᴿ ]Nf)
renNe (fst tᴺᵉ)     δᴿ = fst (tᴺᵉ [ δᴿ ]Ne)
renNe (snd tᴺᵉ)     δᴿ = snd (tᴺᵉ [ δᴿ ]Ne)
renNe (lower tᴺᵉ)   δᴿ = lower (tᴺᵉ [ δᴿ ]Ne)

renNf (neEl tᴺᵉ uᴺᵉ)     δᴿ = neEl (tᴺᵉ [ δᴿ ]Ne) (uᴺᵉ [ δᴿ ]Ne)
renNf (lam tᴺᶠ)          δᴿ = lam (tᴺᶠ [ δᴿ ^ _ ]Nf)
renNf (pair bᴺᶠ tᴺᶠ uᴺᶠ) δᴿ =
  pair (bᴺᶠ [ δᴿ ^ _ ]TyNf) (tᴺᶠ [ δᴿ ]Nf) (uᴺᶠ [ δᴿ ]Nf)
renNf (Code aᴺᶠ)         δᴿ = Code (aᴺᶠ [ δᴿ ]TyNf)
renNf (raise tᴺᶠ)        δᴿ = raise (tᴺᶠ [ δᴿ ]Nf)

renTyNf (Π aᴺᶠ bᴺᶠ) δᴿ = Π (aᴺᶠ [ δᴿ ]TyNf) (bᴺᶠ [ δᴿ ^ _ ]TyNf)
renTyNf (Σ aᴺᶠ bᴺᶠ) δᴿ = Σ (aᴺᶠ [ δᴿ ]TyNf) (bᴺᶠ [ δᴿ ^ _ ]TyNf)
renTyNf (U i)       δᴿ = U i
renTyNf (El tᴺᵉ)    δᴿ = El (tᴺᵉ [ δᴿ ]Ne)
renTyNf (Lift aᴺᶠ)  δᴿ = Lift (aᴺᶠ [ δᴿ ]TyNf)

{-# COMPILE AGDA2HS RenSort        #-}
{-# COMPILE AGDA2HS Item           #-}
{-# COMPILE AGDA2HS ItemVar        #-}
{-# COMPILE AGDA2HS ItemNe         #-}
{-# COMPILE AGDA2HS GenRen newtype #-}
{-# COMPILE AGDA2HS Ren            #-}
{-# COMPILE AGDA2HS Nes            #-}
{-# COMPILE AGDA2HS toNe           #-}
{-# COMPILE AGDA2HS vzItem         #-}
{-# COMPILE AGDA2HS idGen          #-}
{-# COMPILE AGDA2HS renVar         #-}
{-# COMPILE AGDA2HS renNe          #-}
{-# COMPILE AGDA2HS renNf          #-}
{-# COMPILE AGDA2HS renTyNf        #-}
{-# COMPILE AGDA2HS vsItem         #-}
{-# COMPILE AGDA2HS vsGen          #-}
{-# COMPILE AGDA2HS wkGen          #-}
{-# COMPILE AGDA2HS liftGen        #-}
{-# COMPILE AGDA2HS snocGen        #-}
{-# COMPILE AGDA2HS snocGen'       #-}

{-# COMPILE AGDA2HS _,_      inline #-}
{-# COMPILE AGDA2HS _⁺_      inline #-}
{-# COMPILE AGDA2HS _^_      inline #-}
{-# COMPILE AGDA2HS _[_]Var  inline #-}
{-# COMPILE AGDA2HS _[_]Ne   inline #-}
{-# COMPILE AGDA2HS _[_]Nf   inline #-}
{-# COMPILE AGDA2HS _[_]TyNf inline #-}
