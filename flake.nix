{
  description = "Micro-Policies in Rocq";

  inputs = {
    rocq-nom.url = "github:arthuraa/rocq-nom";
    # Share rocq-nom's nixpkgs so that both use the same Rocq 9.2 package set.
    nixpkgs.follows = "rocq-nom/nixpkgs";
  };

  outputs = { self, nixpkgs, rocq-nom }:
    let
      inherit (nixpkgs) lib;

      systems = [ "x86_64-linux" "aarch64-linux" "aarch64-darwin" "x86_64-darwin" ];
      forAllSystems = f: lib.genAttrs systems (system: f (import nixpkgs {
        inherit system;
        overlays = [ rocq-nom.overlays.default ];
      }));

      micro-policies = pkgs: pkgs.rocqPackages.mkRocqDerivation {
        pname = "micro-policies";
        # A path as the version builds from this source tree.
        version = ./.;
        propagatedBuildInputs = with pkgs.rocqPackages; [
          rocq-core
          stdlib
          mathcomp-ssreflect
          mathcomp-fingroup
          mathcomp-algebra
          hierarchy-builder
          deriving
          extructures
          pkgs.rocqPackages.rocq-nom  # not the flake input of the same name
        ];
        # Nothing to install: the build itself checks the proofs.
        installPhase = ''
          mkdir -p $out
          touch $out/built
        '';
      };
    in
    {
      packages = forAllSystems (pkgs: { default = micro-policies pkgs; });

      checks = forAllSystems (pkgs: { default = micro-policies pkgs; });

      devShells = forAllSystems (pkgs: {
        default = pkgs.mkShell {
          inputsFrom = [ (micro-policies pkgs) ];
          # For compiling the Haskell code extracted from os/ (see README.md).
          packages = [ pkgs.ghc ];
        };
      });

      # Build matrix for .github/workflows/nix-github-actions.yml: one job per
      # check and system.  See github.com/actions/runner-images when these
      # labels retire.
      githubActions = let
        runners = {
          x86_64-linux = "ubuntu-26.04";
          aarch64-linux = "ubuntu-26.04-arm";
          aarch64-darwin = "macos-26";
        };
      in {
        matrix.include = lib.concatLists (lib.mapAttrsToList
          (system: os: map (name: {
            inherit name system os;
            attr = "checks.${system}.\"${name}\"";
          }) (builtins.attrNames self.checks.${system}))
          runners);
      };
    };
}
