open import Prelude

module Equiv where

_∼_ : ∀ {ℓ} {ℓ'} {A : Type ℓ} {B : A → Type ℓ'}
    → (f g : (x : A) → B x) → Type (ℓ ⊔ ℓ')
f ∼ g = (x : _) → f x ≡ g x
infixr 4 _∼_

hasLInv : ∀ {ℓ ℓ'} {A : Set ℓ} {B : Set ℓ'} → (A → B) → Type (ℓ ⊔ ℓ')
hasLInv {A = A} {B} f = Σ[ g ∈ (B → A) ] (∀ a → g (f a) ≡ a)

hasRInv : ∀ {ℓ ℓ'} {A : Set ℓ} {B : Set ℓ'} → (A → B) → Type (ℓ ⊔ ℓ')
hasRInv {A = A} {B} f = Σ[ g ∈ (B → A) ] (∀ b → f (g b) ≡ b)

hasQInv : ∀ {ℓ ℓ'} {A : Set ℓ} {B : Set ℓ'} → (A → B) → Type (ℓ ⊔ ℓ')
hasQInv {A = A} {B} f = Σ[ g ∈ (B → A) ] ((∀ a → g (f a) ≡ a) × (∀ b → f (g b) ≡ b))

isEquiv : ∀ {ℓ ℓ'} {A : Set ℓ} {B : Set ℓ'} → (A → B) → Type (ℓ ⊔ ℓ')
isEquiv {A = A} {B} f = hasLInv f × hasRInv f

LInv∼RInv : ∀ {ℓ ℓ'} {A : Set ℓ} {B : Set ℓ'} → (f : A → B)
          → (linv : hasLInv f) (rinv : hasRInv f)
          → ∀ b → linv .₁ b ≡ rinv .₁ b
LInv∼RInv f (g , linv) (h , rinv) b =
  g b ≡⟨ cong g (rinv b) ⟩⁻¹
  g (f (h b)) ≡⟨ linv (h b) ⟩
  h b ∎

isEquiv→hasQInv : ∀ {ℓ ℓ'} {A : Set ℓ} {B : Set ℓ'} → (f : A → B)
                → isEquiv f → hasQInv f
isEquiv→hasQInv f ((g , linv) , (h , rinv)) =
  g , linv , λ b → trans (cong f (LInv∼RInv f (g , linv) (h , rinv) b)) (rinv b)

_≃_ : ∀ {ℓ ℓ'} (A : Set ℓ) (B : Set ℓ') → Type (ℓ ⊔ ℓ')
_≃_ A B = Σ[ f ∈ (A → B) ] isEquiv f

_∙≃_ : ∀ {ℓ ℓ' ℓ''} {A : Set ℓ} {B : Set ℓ'} {C : Set ℓ''}
     → A ≃ B → B ≃ C → A ≃ C
_∙≃_ (f  , (g  , linv)  , (h  , rinv))
     (f' , (g' , linv') , (h' , rinv')) =
     (λ a → f' (f a)) ,
     ((λ c → g (g' c)) , λ a → cong g  (linv' (f a)) ∙ linv a ) ,
     ((λ c → h (h' c)) , λ c → cong f' (rinv (h' c)) ∙ rinv' c)

module _ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (e : A ≃ B) where
  equivFun : A → B
  equivFun = e .₁

  invEq : B → A
  invEq = e .₂ .₁ .₁

  retEq : ∀ a → invEq (equivFun a) ≡ a
  retEq = isEquiv→hasQInv equivFun (e .₂) .₂ .₁

  secEq : ∀ b → equivFun (invEq b) ≡ b
  secEq = isEquiv→hasQInv equivFun (e .₂) .₂ .₂

≃id : ∀ {ℓ} (A : Set ℓ) → A ≃ A
≃id A = id , ((id , λ _ → refl) , id , (λ _ → refl))

≃sym : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} → A ≃ B → B ≃ A
≃sym {A = A} {B} e = f , (g , f∘g∼id) , (g , g∘f∼id)
 where
 f = invEq e
 g = equivFun e
 f∘g∼id = secEq e
 g∘f∼id = retEq e

≃sym-id : ∀ {ℓ} (A : Set ℓ) → ≃sym (≃id A) ≡ ≃id A
≃sym-id A = refl

module _ {ℓ} where
  infixr 2 step-≃ step-≃⁻¹ _≃⟨⟩_
  infix  3 _≃∎

  step-≃ : ∀ {ℓ' ℓ''} (A : Type ℓ) {B : Type ℓ'} {C : Type ℓ''}
         → B ≃ C → A ≃ B → A ≃ C
  step-≃ x p q = q ∙≃ p

  step-≃⁻¹ : ∀ {ℓ' ℓ''} (A : Type ℓ) {B : Type ℓ'} {C : Type ℓ''}
           → B ≃ C → B ≃ A → A ≃ C
  step-≃⁻¹ x p q = (≃sym q) ∙≃ p

  syntax step-≃ x y p   = x ≃⟨ p ⟩ y
  syntax step-≃⁻¹ x y p = x ≃⟨ p ⟩⁻¹ y

  _≃⟨⟩_ : ∀ {ℓ'} (A : Type ℓ) {B : Type ℓ'} → A ≃ B → A ≃ B
  _ ≃⟨⟩ p = p

  _≃∎ : (A : Type ℓ) → A ≃ A
  A ≃∎ = ≃id A
