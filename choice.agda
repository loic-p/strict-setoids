{-# OPTIONS --prop --rewriting --lossy-unification #-}

open import Agda.Primitive
open import lib
open import setoids
open import typeformers
open import views
open import fibrancy
open import cwf
open import nat
open import observational

{- In this file, we define
   * h-propositions
   * propositional truncation and some of its properties (constructor, path constructor, functoriality)
   * the principle of countable choice (under no assumption)
   * the principle of definite description, a.k.a. unique choice (under the assumption of decidable equality)
   * the elimination principle for propositional truncation (under the assumption of decidable equality) -}

{- h-propositions -}

isPropₚ : {Γ : Con} (A : Ty Γ) → Ty Γ
isPropₚ A = Πₚ A (Πₚ (A [ wk A ]ᵀ) (Idₚ (A [ wk A ∘ wk (A [ wk A ]ᵀ) ]ᵀ) ((var0 A) [ wk (A [ wk A ]ᵀ) ]ᵗ) (var0 (A [ wk A ]ᵀ))))


{- Propositional truncation -}

TruncMorphism : SetoidMorphism U U
TruncMorphism .m-el A = mkU (SetoidPt (El A)) (cEmb _) (c₂Emb _) (c₃Emb _)
TruncMorphism .m-rel A B e = mkLift (mkΣ (λ x → cast A B e x) (λ x → cast B A (obseq-symU A B e) x))
TruncMorphism .m-refl A = tt₁

Truncₚ : {Γ : Con} (A : Ty Γ) → Ty Γ
Truncₚ A .m-el γ = mkU (SetoidPt (El (setoidApp A γ))) (cEmb _) (c₂Emb _) (c₃Emb _)
Truncₚ A .m-rel γ₀ γ₁ γe = mkLift (mkΣ (λ x → cast (setoidApp A γ₀) (setoidApp A γ₁) (setoidAppEq A γ₀ γ₁ γe) x) 
                                      (λ x → cast (setoidApp A γ₁) (setoidApp A γ₀) (obseq-symU (setoidApp A γ₀) (setoidApp A γ₁) (setoidAppEq A γ₀ γ₁ γe)) x))
Truncₚ A .m-refl γ = tt₁

Trunc[] : {Γ Δ : Con} (σ : Sub Δ Γ) (A : Ty Γ) → (Truncₚ A) [ σ ]ᵀ ≡ Truncₚ (A [ σ ]ᵀ)
Trunc[] σ A = refl -- holds definitionally


{- Embedding (or, more accurately, projection) into the propositional truncation -}

truncₚ : {Γ : Con} (A : Ty Γ) (a : Tm Γ A) → Tm Γ (Truncₚ A)
truncₚ A a .t-el γ = tmApp A a γ
truncₚ A a .t-rel γ₀ γ₁ e = ★
truncₚ A a .t-refl γ = tt

trunc[] : {Γ Δ : Con} (σ : Sub Δ Γ) (A : Ty Γ) (a : Tm Γ A)
        → (truncₚ A a) [ σ ]ᵗ ≡ truncₚ (A [ σ ]ᵀ) (a [ σ ]ᵗ)
trunc[] σ A a = refl -- holds definitionally


{- The propositional truncation of a type is a proposition -}

isPropTruncₚ : {Γ : Con} (A : Ty Γ) → Tm Γ (isPropₚ (Truncₚ A))
isPropTruncₚ A .t-el γ a b = ★
isPropTruncₚ A .t-rel γ₀ γ₁ e a b x a₁ b₁ x₁ = ★
isPropTruncₚ A .t-refl γ a a₁ = tt

isPropTrunc[] : {Γ Δ : Con} (σ : Sub Δ Γ) (A : Ty Γ) → (isPropTruncₚ A) [ σ ]ᵗ ≡ isPropTruncₚ (A [ σ ]ᵀ)
isPropTrunc[] σ A = refl -- holds definitionally


{- Propositional truncation is a functor -}

Trunc-funₚ : {Γ : Con} (A B : Ty Γ) (b : Tm (Γ ▹ A) (B [ wk A ]ᵀ)) (a : Tm Γ (Truncₚ A)) → Tm Γ (Truncₚ B)
Trunc-funₚ {Γ} A B b a .t-el γ =
  mkPt (b .t-el (Σᵤ-pair Γ A γ (tmApp (Truncₚ A) a γ .p-el)))
       (b .t-rel (Σᵤ-pair Γ A γ (tmApp (Truncₚ A) a γ .p-el)) (Σᵤ-pair Γ A γ (tmApp (Truncₚ A) a γ .p-el)) (mkΣ (γ .p-rel) (a .t-el γ .p-rel)))
       (b .t-refl (Σᵤ-pair Γ A γ (tmApp (Truncₚ A) a γ .p-el)))
Trunc-funₚ {Γ} A B b a .t-rel γ₀ γ₁ γe = ★
Trunc-funₚ {Γ} A B b a .t-refl γ = tt

Trunc-fun[] : {Γ Δ : Con} (σ : Sub Δ Γ) (A B : Ty Γ) (b : Tm (Γ ▹ A) (B [ wk A ]ᵀ)) (a : Tm Γ (Truncₚ A))
            → (Trunc-funₚ A B b a) [ σ ]ᵗ ≡ Trunc-funₚ (A [ σ ]ᵀ) (B [ σ ]ᵀ) (b [ ↑ σ A ]ᵗ) (a [ σ ]ᵗ)
Trunc-fun[] σ A B b a = refl -- holds definitionally


{- Countable choice -}

Setoidℕeq→≡ : (n m : SetoidPt (El ℕᵤ)) (e : nateq (n .p-el) (m .p-el)) → n ≡ m
Setoidℕeq→≡ n m e with nateq→≡ e
...               | refl = SetoidPt-eq₂ (El ℕᵤ) (nateq-is-hProp (m .p-el) (m .p-el) _ (m .p-rel)) tt tt

ACℕ : (P : SetoidMorphism Setoidℕ U) (h : SetoidPt (El (Πᵤ SetoidℕU (TruncMorphism ∘ P)))) → SetoidPt (El (Πᵤ SetoidℕU P))
ACℕ P h .p-el n = h .p-el n .p-el
ACℕ P h .p-rel n m e =
  transp (λ m → El-eq (P .m-el n .U-inU) (P .m-el m .U-inU) (h .p-el n .p-el) (h .p-el m .p-el)) (Setoidℕeq→≡ n m e) (h .p-el n .p-rel)
ACℕ P h .p-refl n = h .p-el n .p-refl

ACℕₚ : {Γ : Con} (P : Ty (Γ ▹ ℕₚ)) (h : Tm Γ (Πₚ ℕₚ (Truncₚ P))) → Tm Γ (Truncₚ (Πₚ ℕₚ P))
ACℕₚ P h .t-el γ = ACℕ (partialApp U ℕₚ P γ) (tmApp (Πₚ ℕₚ (Truncₚ P)) h γ)
ACℕₚ P h .t-rel γ₀ γ₁ γe = ★
ACℕₚ P h .t-refl γ = tt

ACℕ[] : {Γ Δ : Con} (σ : Sub Δ Γ) (P : Ty (Γ ▹ ℕₚ)) (h : Tm Γ (Πₚ ℕₚ (Truncₚ P)))
      → (ACℕₚ P h) [ σ ]ᵗ ≡ ACℕₚ (P [ ↑ σ ℕₚ ]ᵀ) (h [ σ ]ᵗ)
ACℕ[] σ P h = refl -- holds definitionally


{- Definite description, also known as unique choice (under the assumption of decidable equalities) -}

module _ (dec-eq : {ℓ : Level} (A : Set ℓ) → A → A → Bool)
         (dec-sound : {ℓ : Level} (A : Set ℓ) (a b : A) → dec-eq A a b ≡ true → a ≡ b)
         (dec-complete : {ℓ : Level} (A : Set ℓ) (a b : A) → a ≡ b → dec-eq A a b ≡ true) where

  false≢true : false ≡ true → ⊥
  false≢true ()

  decp-bool : (b : Bool) → decp (b ≡ true)
  decp-bool true = yes refl
  decp-bool false = no false≢true

  decp-eq : {ℓ : Level} {A : Set ℓ} (a b : A) → decp (a ≡ b)
  decp-eq a b = aux (decp-bool (dec-eq _ a b)) 
    where
      aux : decp (dec-eq _ a b ≡ true) → decp (a ≡ b)
      aux (yes h) = yes (dec-sound _ a b h)
      aux (no h) = no (λ h' → h (dec-complete _ a b h'))

  with-dec-eq-aux : ∀ {ℓ₁ ℓ₂} (A : Set ℓ₁) (a : A) (P : A → Set ℓ₂) (diag : P a) (antidiag : (b : A) → (a ≡ b → ⊥) → P b)
                      (b : A) (h : decp (a ≡ b)) → P b
  with-dec-eq-aux A a P diag antidiag b (yes h) = transp P h diag
  with-dec-eq-aux A a P diag antidiag b (no h) = antidiag b h

  with-dec-eq : ∀ {ℓ₁ ℓ₂} (A : Set ℓ₁) (a : A) (P : A → Set ℓ₂) (diag : P a) (antidiag : (b : A) → (a ≡ b → ⊥) → P b)
                (b : A) → P b
  with-dec-eq A a P diag antidiag b = with-dec-eq-aux A a P diag antidiag b (decp-eq a b)

  with-dec-eq-aux-β : ∀ {ℓ₁ ℓ₂} (A : Set ℓ₁) (a : A) (P : A → Set ℓ₂) (diag : P a) (antidiag : (b : A) → (a ≡ b → ⊥) → P b) (h : decp (a ≡ a))
                → with-dec-eq-aux A a P diag antidiag a h ≡ diag
  with-dec-eq-aux-β A a P diag antidiag (yes h) = refl
  with-dec-eq-aux-β A a P diag antidiag (no h) with (h refl)
  with-dec-eq-aux-β A a P diag antidiag (no h) | ()

  with-dec-eq-β : ∀ {ℓ₁ ℓ₂} (A : Set ℓ₁) (a : A) (P : A → Set ℓ₂) (diag : P a) (antidiag : (b : A) → (a ≡ b → ⊥) → P b) 
                → with-dec-eq A a P diag antidiag a ≡ diag
  with-dec-eq-β A a P diag antidiag = with-dec-eq-aux-β A a P diag antidiag (decp-eq a a)

  DD-el : (A : SetoidPt U) (a : SetoidPt (El (setoidApp TruncMorphism A)))
        → (El A) .s-el
  DD-el A a = a .p-el .p-el

  DD-rel-pre : (A₀ A₁ : SetoidPt U) (Ae : SetoidEq A₀ A₁)
               (hA₀ : (a b : SetoidPt (El A₀)) → obseq-El A₀ A₀ a b) (hA₁ : (a b : SetoidPt (El A₁)) → obseq-El A₁ A₁ a b)
               (a₀ : SetoidPt (El (setoidApp TruncMorphism A₀))) (a₁ : SetoidPt (El (setoidApp TruncMorphism A₁)))
             → El-eq (A₀ .p-el .U-inU) (A₁ .p-el .U-inU) (DD-el A₀ a₀) (DD-el A₁ a₁)
  DD-rel-pre A₀ A₁ Ae hA₀ hA₁ a₀ a₁ =
    obseq-trans A₁ A₁ (obseq-reflU A₁) A₀ (cast A₀ A₁ Ae (a₀ .p-el)) (a₁ .p-el) (a₀ .p-el)
                (hA₁ (cast A₀ A₁ Ae (a₀ .p-el)) (a₁ .p-el))
                (cast-eq A₀ A₁ Ae (a₀ .p-el))

  DD-rel-aux₁ : (A₀ : SetoidPt U) (a₀ : SetoidPt (El (setoidApp TruncMorphism A₀)))
              → El-eq (A₀ .p-el .U-inU) (A₀ .p-el .U-inU) (DD-el A₀ a₀) (DD-el A₀ a₀)
  DD-rel-aux₁ A₀ a₀ = a₀ .p-el .p-rel

  DD-rel-aux₂ : (A₀ : SetoidPt U) (hA₀ : (a b : SetoidPt (El A₀)) → obseq-El A₀ A₀ a b)
                (a₀ : SetoidPt (El (setoidApp TruncMorphism A₀))) (a₁ : SetoidPt (El (setoidApp TruncMorphism A₀)))
              → El-eq (A₀ .p-el .U-inU) (A₀ .p-el .U-inU) (DD-el A₀ a₀) (DD-el A₀ a₁)
  DD-rel-aux₂ A₀ hA₀ a₀ a₁ =
    with-dec-eq (SetoidPt (El (setoidApp TruncMorphism A₀))) a₀ (λ b → El-eq (A₀ .p-el .U-inU) (A₀ .p-el .U-inU) (DD-el A₀ a₀) (DD-el A₀ b))
      (DD-rel-aux₁ A₀ a₀) (λ b Hb → DD-rel-pre A₀ A₀ (obseq-reflU A₀) hA₀ hA₀ a₀ b) a₁

  DD-rel : (A₀ A₁ : SetoidPt U) (Ae : SetoidEq A₀ A₁)
           (hA₀ : (a b : SetoidPt (El A₀)) → obseq-El A₀ A₀ a b) (hA₁ : (a b : SetoidPt (El A₁)) → obseq-El A₁ A₁ a b)
           (a₀ : SetoidPt (El (setoidApp TruncMorphism A₀))) (a₁ : SetoidPt (El (setoidApp TruncMorphism A₁)))
         → El-eq (A₀ .p-el .U-inU) (A₁ .p-el .U-inU) (DD-el A₀ a₀) (DD-el A₁ a₁)
  DD-rel A₀ A₁ Ae hA₀ hA₁ a₀ a₁ =
    with-dec-eq (SetoidPt U) A₀
                (λ B → (Be : SetoidEq A₀ B) (hB : (a b : SetoidPt (El B)) → obseq-El B B a b)
                       (a₀ : SetoidPt (El (setoidApp TruncMorphism A₀))) (b : SetoidPt (El (setoidApp TruncMorphism B)))
                       → El-eq (A₀ .p-el .U-inU) (B .p-el .U-inU) (DD-el A₀ a₀) (DD-el B b))
                (λ Be hB a₀ a₁ → DD-rel-aux₂ A₀ hA₀ a₀ a₁) (λ B HB Be hB a₀ b → DD-rel-pre A₀ B Be hA₀ hB a₀ b) A₁ Ae hA₁ a₀ a₁

  DD-refl-aux₁ : (A : SetoidPt U) (a : SetoidPt (El (setoidApp TruncMorphism A)))
               → El-refl (A .p-el .U-inU₂) (DD-el A a) (DD-rel-aux₁ A a)
  DD-refl-aux₁ A a = a .p-el .p-refl

  DD-refl-aux₂ : (A : SetoidPt U) (hA : (a b : SetoidPt (El A)) → obseq-El A A a b) (a : SetoidPt (El (setoidApp TruncMorphism A)))
               → El-refl (A .p-el .U-inU₂) (DD-el A a) (DD-rel-aux₂ A hA a a)
  DD-refl-aux₂ A hA a =
    transpᵢ (λ X → El-refl (A .p-el .U-inU₂) (DD-el A a) X)
            (sym (with-dec-eq-β (SetoidPt (El (setoidApp TruncMorphism A))) a
                                (λ b → El-eq (A .p-el .U-inU) (A .p-el .U-inU) (DD-el A a) (DD-el A b))
                                (DD-rel-aux₁ A a) (λ b Hb → DD-rel-pre A A (obseq-reflU A) hA hA a b)))
            (DD-refl-aux₁ A a)

  DD-refl : (A : SetoidPt U) (hA : (a b : SetoidPt (El A)) → obseq-El A A a b) (a : SetoidPt (El (setoidApp TruncMorphism A)))
          → El-refl (A .p-el .U-inU₂) (DD-el A a) (DD-rel A A (A .p-rel) hA hA a a)
  DD-refl A hA a =
    transpᵢ (λ X → El-refl (A .p-el .U-inU₂) (DD-el A a) (X (A .p-rel) hA a a))
            (sym (with-dec-eq-β (SetoidPt U) A
                                (λ B → (Be : SetoidEq A B) (hB : (a b : SetoidPt (El B)) → obseq-El B B a b)
                                       (a : SetoidPt (El (setoidApp TruncMorphism A))) (b : SetoidPt (El (setoidApp TruncMorphism B)))
                                       → El-eq (A .p-el .U-inU) (B .p-el .U-inU) (DD-el A a) (DD-el B b))
                                (λ Be hB a₀ a₁ → DD-rel-aux₂ A hA a₀ a₁) (λ B HB Be hB a b → DD-rel-pre A B Be hA hB a b)))
            (DD-refl-aux₂ A hA a)


  {- DDₚ is the proof of unique choice -}

  DDₚ : {Γ : Con} (A : Ty Γ) (hA : Tm Γ (isPropₚ A)) (a : Tm Γ (Truncₚ A)) → Tm Γ A
  DDₚ A hA a .t-el γ = DD-el (setoidApp A γ) (tmApp (Truncₚ A) a γ)
  DDₚ A hA a .t-rel γ₀ γ₁ γe =
    DD-rel (setoidApp A γ₀) (setoidApp A γ₁) (setoidAppEq A γ₀ γ₁ γe)
           (λ a b → tmApp (isPropₚ A) hA γ₀ .p-el a b) (λ a b → tmApp (isPropₚ A) hA γ₁ .p-el a b)
           (tmApp (Truncₚ A) a γ₀) (tmApp (Truncₚ A) a γ₁) 
  DDₚ A hA a .t-refl γ = DD-refl (setoidApp A γ) (λ a b → tmApp (isPropₚ A) hA γ .p-el a b) (tmApp (Truncₚ A) a γ)

  DD[] : {Γ Δ : Con} (σ : Sub Δ Γ) (A : Ty Γ) (hA : Tm Γ (isPropₚ A)) (a : Tm Γ (Truncₚ A))
       → (DDₚ A hA a) [ σ ]ᵗ ≡ DDₚ (A [ σ ]ᵀ) (hA [ σ ]ᵗ) (a [ σ ]ᵗ)
  DD[] σ A hA a = refl -- holds definitionally


  {- With DDₚ and Trunc-funₚ, we can derive the elimination principle for propositional truncation [exercise] -}

