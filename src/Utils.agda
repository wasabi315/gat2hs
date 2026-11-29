module Utils where

open import Agda.Builtin.Equality public
import Agda.Builtin.Equality.Rewrite
open import Agda.Primitive public
open import Agda.Builtin.Nat public
import Haskell.Prelude

-- 'Resurrect' can be thought of a definitional version of the following record:
--
-- > record Resurrect (@0 A : Set) where
-- >   field
-- >     unwrap : A
--
-- 'Resurrect' is obviously unsafe in generated Haskell code, but we explicitly
-- don't write a COMPILE pragma, so we get an error if we try to include it in
-- the compiled code anyway!
{-# POLARITY Resurrect ++ #-}
postulate
  Resurrect : @0 Set → Set
  Resurrect≡ : (A : Set) → Resurrect A ≡ A
  {-# REWRITE Resurrect≡ #-}

private variable
  ℓ : Level
  a : Set _
  @0 x y : a

sym : x ≡ y → y ≡ x
sym refl = refl

tr : (p : @0 a → Set ℓ) → @0 x ≡ y → p x → p y
tr p refl d = d
{-# COMPILE AGDA2HS tr #-}
