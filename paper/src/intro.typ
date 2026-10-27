
#import "../code/macros.typ": *
= Introduction

There exist many different tools for formalizing theorems in mathematics.
Many of these tools, and in particular the notable Agda, Rocq, and Lean (previously Coq) projects depend on the Calculus of Inductive Constructions, a type theory that permits polymorphism, dependent types (i.e., predicates on values), as well as notably induction.

However, each of these features, polymorphism and dependency (Girard) and induction (Burali-Forti and Curry) are known to cause paradoxical behavior in many situations.
Indeed, the simplest example of a paradox is definable with Agda merely by admitting non-positive types

```Agda
data Void where

data T : Set where
  MkT : (T -> Void) -> T
```

From this short fragment, we can reason that `T -> Void` must be inhabited, for we can pattern match against `T`
- If `MkT x` were to be provided as an inhabitant, then we could match and yield `T -> Void`, our goal
- If `T` has no inhabitants (the only other case), then `T -> Void` must be trivial (this is the absurd lambda)

We can then reason that `T` itself must be inhabited, because `T -> Void` is inhabited, we apply `MkT`, yielding `T`.
Then, `Void` must be inhabited.
This is essentially a very long-winded version of the Liar Paradox, "this statement is proved by its own negation".

Curry's paradox involves the fact that just because a term is $beta$-reducible does not make it $beta$-normalizing.
The simplest example of this is $mu$ (called `rec` in some languages), which is defined as $mu f = f f$, i.e., the minimal inductive function.
However, $mu mu$ is both reducible and is its own reduct.

Girard's paradox, while beyond the scope here to describe in full, necessitates a full universe hierarchy (akin to the set-class distinction in set theory).

== Other Foundations

There are multiple other ways to formalize mathematics, most related to set theories, though some related to more minimal type theories or other logics.

The first group that should be discussed are those that are not based on either set theory or logic.
There are many miscellaneous provers like this.
Arguably the "theorem prover" most like this is Prolog.
Rather than dealing with set theory or type theory (indeed, ensuring invariants about terms is notoriously hard in Prolog), it instead deals with a logic roughly based on first order logic without implication.
In other words, the two _pure_ and _primitive_ constructions of note are `:-`, which separates a singular goal from a possible proof of it, and `,`, which is the logical conjunction.

Note that the distinction of _pure_ and _primitive_ is very salient.
For instance, the infamous cut is _primitive_ but is not at all pure, and is actually distinguished because it is impure.
Likewise, both `=` and `;` could be implemented as Prolog predicates.

There are a couple of issues with Prolog as a logic, however.
Firstly, the aforementioned impurity makes reasoning a pain (for instance, `P , Q` may not be true even if `P` is true and `Q` is independently true).

There are also more unique approaches, like rewriting logic (based on term algebras), used by Maude.

Another possible foundation is set theory and the logics associated with it.
This is the approach preferred by Metamath, and it comes with its own problems.
While this approach is simple in spirit, this simplicity also leads to a large amount of complexity and verbosity.
The language is also somewhat hard to formalize, as is any language that deals with a nebulous "set of all terms".

The final foundation we shall discuss is simplified type theory, and specifically, $lambda_Pi$.
To extend the simply typed lambda calculus, $lambda_->$, we have a couple of choices
- Add recursion; however, this comes by itself with the problem of recursion mentioned before
- Add polymorphism $lambda_2$, which allows terms to depend on types.
- Add dependent types, yielding $lambda_Pi$, the simplest predicate logic
- Add arrow kinds, $lambda_omega$, which is mostly pointless without $Lambda$ (it allows for the definition of generic types, but without $Lambda$ these can't be _used_ generically)

In particular, by implementing the $lambda_Pi$ calculus Twelf has managed to gain some prominence as a theorem prover.
For this reason, we build on the $lambda_Pi$ calculus here.

== Goals

Our goal here is not to present an alternative to the full LF calculus, nor to any other calculus.
As a matter of fact, the goal of this, if any, is to present an alternative to the sequent calculus itself.
Namely, we seek to present a system that is a couple of things:
- Provably consistent
- Provably terminating
- Entirely syntactic (i.e., a theory of it is merely a function that follows from the rules of the system as stated)
- Simple enough to be stated concisely
- Have a finite syntax

To see what the goal of this is, it can be helpful to see what goals this _doesn't_ achieve
- A nice encoding of terms. As a matter of fact, each term encodes its entire context, so most terms have a lot of introduction steps
- An inductive, reflective or any other complex system that, while nice, is unnecessary for basic proofs. We seek to model the sequent calculus, which is useful in large part because it is minimal. Adding induction blows up the size of the system
