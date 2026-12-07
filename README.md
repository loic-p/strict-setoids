## A strict, proof-relevant setoid model

Setoids (types equipped with an equality relation) are a standard technique to add extensionality features to Martin-Löf type theory. 

In his PhD thesis, Martin Hofmann defined a model of `CIC + extensionality` in plain `CIC`, by interpreting contexts as setoids, types as dependent setoids and terms as dependent setoid morphisms. Unfortunately, Martin Hofmann's model does not preserve conversion: there are terms that are convertible in `CIC + extensionality`, but which are not translated to convertible terms of `CIC`. Thus, Hofmann's model actually works at the level of typing derivations, not terms. In his LICS'99 paper, Altenkirch proposed a slightly different model, where the setoids have definitionally proof-irrelevant equality relations. This repairs the issues with conversion, but comes at the price of destroying the computational content of equalities. In particular, Altenkirch's model does not handle the principle of *unique choice*.

In this repository, we revisit Hofmann's setoid model with a new twist -- instead of using Hofmann's naïve definition of setoids, we use a definition inspired by Pédrot's strict presheaves. This lets us have the best of both world: a translation that preserves conversion, and still preserves the computational content of equality proofs.

- `lib.agda`: preliminary definitions. In order to use PMP's construction, we need a definitionally proof-irrelevant equality type with a "strong J" eliminator. This is implemented by the rewrite rule `transp-refl`.
- `setoids.agda`: definition of (PMP-style) setoids, and of the universe of small setoids.
- `typeformers.agda`: definition of the setoid of natural numbers, dependent products of setoids, dependent sums, quotients (WIP)
- `views.agda`: auxiliary definitions to help doing induction on the universe of small setoids. Proof that the setoid equality is reflexive and symmetric. 
- `fibrancy.agda`: definition of transitivity for the setoid equality, and type coercion.
- `cwf.agda`: arranging all the pieces in a category with families. The resulting CwF supports Pi types (with η) and positive Σ types (without η)
- `nat.agda`: adding natural numbers with large elimination to the CwF. Nat is in its own file because it is quite slow to typecheck.
- `observational.agda`: adding observational features to the CwF. We define an observational equality which supports funext, propext, UIP. It computes via a cast operator, as in OTT.

From our explanations, we might hope that our model supports unique choice. However, there is a catch: in order to preserve definitional eta and xi rules, we are forced to use a category of setoids where the morphisms preserve reflexivity (this observation was already made by Hofmann). However, unlike the standard setoid E-category, this category does NOT support unique choice constructively. But we have one more trick up our sleeve: if equality is decidable in the metatheory (i.e. every type is discrete), then we can recover unique choice. This is proved in the following file:

- `choice.agda`: adding choice principles to the CwF. We define propositional truncation, and we derive countable choice. We also derive unique choice, assuming decidable equality in the metatheory 


Decidable equality at all types might sound like a lot to ask from our metatheory, but it turns out that type theory with decidable equality is not so unreasonable... 

TODO: quotients, add a second universe level
