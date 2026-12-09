# Micro-Policies in Rocq

### Description

Rocq formalization accompanying the paper:
- Micro-Policies: A Framework for Verified, Tag-Based Security Monitors. Arthur
  Azevedo de Amorim, Maxime Dénès, Nick Giannarakis, Cătălin Hriţcu, Benjamin
  C. Pierce, Antal Spector-Zabusky, Andrew Tolmach. In 36th IEEE Symposium on
  Security and Privacy (Oakland S&P),
  May 2015. (http://prosecco.gforge.inria.fr/personal/hritcu/publications/micro-policies.pdf)

### Prerequisites

- Rocq 9.2 (https://rocq-prover.org)
- The Mathematical Components library 2.6 (https://math-comp.github.io), with
  Hierarchy Builder
- The Extensional Structures library 0.6 (https://github.com/arthuraa/extructures)
- The deriving library 0.2 (https://github.com/arthuraa/deriving)
- The rocq-nom library (https://github.com/arthuraa/rocq-nom)

The `flake.nix` file pins all of them.  With Nix (and flakes enabled), you can
check the proofs with

    nix build

or get a shell with all the dependencies with `nix develop`.

The `lib/word.v` and `lib/hseq.v` files come from the CoqUtils library
(https://github.com/arthuraa/coq-utils), which this development used to depend
on.

### Compiling

    make -j

### Extraction

    make extract-os

extracts the compartmentalization machine of `os/os.v` to Haskell code in
`os/extracted/`.  This code does not compile with GHC yet: the extraction of
the MathComp algebraic structures produces ill-typed Haskell code.  The Haskell
programs in `os/haskell/` and the overrides in `os/extra/` were written for
the extraction of earlier versions of Coq and MathComp, and have not been
ported.

### License

This development is distributed under the MIT license (see `LICENSE`)
