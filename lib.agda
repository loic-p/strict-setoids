{-# OPTIONS --prop --rewriting #-}

open import Agda.Primitive

module lib where

infix 4 _≡_

record Σ {ℓ₁ ℓ₂ : Level} (A : Set ℓ₁) (P : A → Set ℓ₂) : Set (ℓ₁ ⊔ ℓ₂) where
  eta-equality
  constructor mkΣ
  field
    fst : A
    snd : P fst

open Σ public

record & {ℓ₁ ℓ₂ : Level} (A : Prop ℓ₁) (P : A → Prop ℓ₂) : Prop (ℓ₁ ⊔ ℓ₂) where
  constructor mk&
  field
    fst : A
    snd : P fst

open & public

record Unit : Set where
  eta-equality
  constructor ★

open Unit public

record ⊤ : Prop where
  constructor tt

record Unit₁ : Set₁ where
  eta-equality
  constructor ★₁

open Unit₁ public

record ⊤₁ : Prop₁ where
  constructor tt₁

record Unit₂ : Set₂ where
  eta-equality
  constructor ★₂

open Unit₂ public

record ⊤₂ : Prop₂ where
  constructor tt₂

record ⊤ℓ {ℓ : Level} : Prop ℓ where
  constructor ttℓ

data Empty : Set where

data ⊥ : Prop where

data Empty₁ : Set₁ where

data ⊥₁ : Prop₁ where

data Empty₂ : Set₂ where

data ⊥₂ : Prop₂ where

data ℕ : Set where
  zero : ℕ
  suc : ℕ → ℕ

data Bool : Set where
  true : Bool
  false : Bool

data _≡_ {ℓ : Level} {A : Set ℓ} (a : A) : A → Prop ℓ where
  refl : a ≡ a

data decp {ℓ : Level} (A : Prop ℓ) : Set ℓ where
  yes : A → decp A
  no : (A → ⊥) → decp A

record Lift {ℓ : Level} (A : Set ℓ) : Set (lsuc ℓ) where
  eta-equality
  constructor mkLift
  field
    lift : A

open Lift public

record Liftp {ℓ : Level} (A : Prop ℓ) : Prop (lsuc ℓ) where
  eta-equality
  constructor mkLiftp
  field
    liftp : A

open Liftp public

postulate transp : {ℓ₁ ℓ₂ : Level} {A : Set ℓ₁} {a : A} (P : A → Set ℓ₂) {b : A} (e : a ≡ b) (t : P a) → P b
postulate transpᵢ : {ℓ₁ ℓ₂ : Level} {A : Set ℓ₁} {a : A} (P : A → Prop ℓ₂) {b : A} (e : a ≡ b) (t : P a) → P b
postulate transp-refl : {ℓ₁ ℓ₂ : Level} {A : Set ℓ₁} {a : A} (P : A → Set ℓ₂) (e : a ≡ a) (t : P a) → transp P e t ≡ t

{-# BUILTIN REWRITE _≡_ #-}
{-# REWRITE transp-refl   #-}

sym : {ℓ : Level} {A : Set ℓ} {a b : A} → a ≡ b → b ≡ a
sym refl = refl

J : {ℓ₁ ℓ₂ : Level} {A : Set ℓ₁} {a : A} (P : (b : A) → a ≡ b → Set ℓ₂) {b : A} (e : a ≡ b) (t : P a refl) → P b e
J {a = a} P {b = b} e t = transp (λ b → (e : a ≡ b) → P b e) e (λ e → t) e

J₂ : {ℓ₁ ℓ₂ ℓ₃ : Level} {A : Set ℓ₁} {a : A} {B : Set ℓ₂} {b : B} (P : (a' : A) → a ≡ a' → (b' : B) → b ≡ b' → Set ℓ₃) {a' : A} (e : a ≡ a') {b' : B} (f : b ≡ b')
     → (t : P a refl b refl) → P a' e b' f
J₂ {a = a} {B = B} {b = b} P e = J (λ a' e → {b' : B} (f : b ≡ b') (t : P a refl b refl) → P a' e b' f) e (J (P a refl))

J₃ : {ℓ₁ ℓ₂ ℓ₃ ℓ₄ : Level} {A : Set ℓ₁} {a : A} {B : Set ℓ₂} {b : B} {C : Set ℓ₃} {c : C} (P : (a' : A) → a ≡ a' → (b' : B) → b ≡ b' → (c' : C) → c ≡ c' → Set ℓ₄)
     {a' : A} (e : a ≡ a') {b' : B} (f : b ≡ b') {c' : C} (g : c ≡ c')
     → (t : P a refl b refl c refl) → P a' e b' f c' g
J₃ {a = a} {B = B} {b = b} {C = C} {c = c} P e =
  J (λ a' e → {b' : B} (f : b ≡ b') {c' : C} (g : c ≡ c') (t : P a refl b refl c refl) → P a' e b' f c' g) e
    (λ f → J (λ b' f → {c' : C} (g : c ≡ c') (t : P a refl b refl c refl) → P a refl b' f c' g) f (J (P a refl b refl)))

Jᵢ : {ℓ₁ ℓ₂ : Level} {A : Set ℓ₁} {a : A} (P : (b : A) → a ≡ b → Prop ℓ₂) {b : A} (e : a ≡ b) (t : P a refl) → P b e
Jᵢ {a = a} P {b = b} e t = transpᵢ (λ b → (e : a ≡ b) → P b e) e (λ e → t) e

data nateq : ℕ → ℕ → Set where
  nateq-zero : nateq zero zero
  nateq-suc : {n m : ℕ} → nateq n m → nateq (suc n) (suc m)

nateq-refl : (n : ℕ) → nateq n n
nateq-refl zero = nateq-zero
nateq-refl (suc n) = nateq-suc (nateq-refl n)

nateq-sym : {n m : ℕ} → nateq n m → nateq m n
nateq-sym nateq-zero = nateq-zero
nateq-sym (nateq-suc e) = nateq-suc (nateq-sym e)

nateq-trans : {n m l : ℕ} → nateq n m → nateq m l → nateq n l
nateq-trans nateq-zero e₂ = e₂
nateq-trans (nateq-suc e₁) (nateq-suc e₂) = nateq-suc (nateq-trans e₁ e₂)

cong : {ℓ : _} {A B : Set ℓ} → (f : A → B) → {a b : A} → (e : a ≡ b) → f a ≡ f b
cong f refl = refl

nateq-is-hProp : (n m : ℕ) (e₁ e₂ : nateq n m) → e₁ ≡ e₂
nateq-is-hProp zero zero nateq-zero nateq-zero = refl
nateq-is-hProp (suc n) (suc m) (nateq-suc e₁) (nateq-suc e₂) = cong nateq-suc (nateq-is-hProp n m e₁ e₂)

nateq→≡ : {n m : ℕ} → nateq n m → n ≡ m
nateq→≡ nateq-zero = refl
nateq→≡ (nateq-suc e) = cong suc (nateq→≡ e)

_↔_ : {ℓ₁ ℓ₂ : Level} (P : Set ℓ₁) (Q : Set ℓ₂) → Set (ℓ₁ ⊔ ℓ₂)
P ↔ Q = Σ (P → Q) (λ _ → Q → P)

equiv-refl : {ℓ : Level} (P : Set ℓ) → P ↔ P
equiv-refl P = mkΣ (λ x → x) (λ x → x)

equiv-sym : {ℓ : Level} {P Q : Set ℓ} → P ↔ Q → Q ↔ P
equiv-sym e = mkΣ (e .snd) (e .fst)

equiv-trans : {ℓ : Level} {P Q R : Set ℓ} → P ↔ Q → Q ↔ R → P ↔ R
equiv-trans e₀ e₁ = mkΣ (λ x → e₁ .fst (e₀ .fst x)) (λ x → e₀ .snd (e₁ .snd x))
