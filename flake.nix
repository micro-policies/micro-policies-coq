{
  description = "Micro-Policies in Rocq";

  inputs = {
    rocq-nom.url = "github:arthuraa/rocq-nom";
    # Share rocq-nom's nixpkgs so that both use the same Rocq 9.2 package set.
    nixpkgs.follows = "rocq-nom/nixpkgs";
  };

  outputs = { self, nixpkgs, rocq-nom }:
    let
      system = "x86_64-linux";
      pkgs = import nixpkgs {
        inherit system;
        overlays = [ rocq-nom.overlays.default ];
      };
      rocqPackages = pkgs.rocqPackages;

      rocqDeps = with rocqPackages; [
        rocq-core
        stdlib
        mathcomp-ssreflect
        mathcomp-fingroup
        mathcomp-algebra
        hierarchy-builder
        deriving
        extructures
        rocqPackages.rocq-nom  # not the flake input of the same name
      ];

      micro-policies = rocqPackages.mkRocqDerivation {
        pname = "micro-policies";
        # A path as the version builds from this source tree.
        version = ./.;
        propagatedBuildInputs = rocqDeps;
        # Nothing to install: the build itself checks the proofs.
        installPhase = ''
          mkdir -p $out
          touch $out/built
        '';
      };
    in
    {
      packages.${system}.default = micro-policies;

      checks.${system}.default = micro-policies;

      devShells.${system}.default = pkgs.mkShell {
        inputsFrom = [ micro-policies ];
        # For compiling the Haskell code extracted from os/ (see os/Makefile).
        packages = [ pkgs.ghc ];
      };
    };
}
