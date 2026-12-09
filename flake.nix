{
  description = "Micro-Policies in Coq";

  inputs = {
    # Coq 8.9 + Mathematical Components 1.9, as required by the README.
    nixpkgs = {
      url = "github:NixOS/nixpkgs/nixos-20.03";
      flake = false;
    };
    extructures = {
      url = "github:arthuraa/extructures/v0.2.0";
      flake = false;
    };
    coq-utils = {
      url = "github:arthuraa/coq-utils/ce97408b510125c3146d3300ee637b16f37b9379";
      flake = false;
    };
  };

  outputs = { self, nixpkgs, extructures, coq-utils }:
    let
      system = "x86_64-linux";
      pkgs = import nixpkgs { inherit system; config = { }; overlays = [ ]; };
      coqPackages = pkgs.coqPackages_8_9;
      inherit (coqPackages) coq;
      mathcomp = coqPackages.mathcomp_1_9;

      # Build a coq_makefile-based library and install it into user-contrib.
      mkCoqLib = { pname, version, src, propagatedBuildInputs ? [ ] }:
        pkgs.stdenv.mkDerivation {
          name = "coq${coq.coq-version}-${pname}-${version}";
          inherit src propagatedBuildInputs;
          buildInputs = [ coq ];
          enableParallelBuilding = true;
          configurePhase = ''
            coq_makefile -f _CoqProject -o Makefile
          '';
          installFlags = [ "COQLIB=$(out)/lib/coq/${coq.coq-version}/" ];
        };

      extructuresPkg = mkCoqLib {
        pname = "extructures";
        version = "0.2.0";
        src = extructures;
        propagatedBuildInputs = [ mathcomp ];
      };

      coqUtilsPkg = mkCoqLib {
        pname = "coq-utils";
        version = "ce97408b";
        src = coq-utils;
        propagatedBuildInputs = [ mathcomp extructuresPkg ];
      };

      buildDeps = [ coq mathcomp extructuresPkg coqUtilsPkg ];
    in
    {
      packages.${system} = {
        extructures = extructuresPkg;
        coq-utils = coqUtilsPkg;
        default = pkgs.stdenv.mkDerivation {
          name = "micro-policies-coq";
          src = self;
          buildInputs = buildDeps;
          enableParallelBuilding = true;
          installPhase = ''
            mkdir -p $out
            cp -r . $out/
          '';
        };
      };

      devShells.${system}.default = pkgs.mkShell {
        buildInputs = buildDeps;
      };
    };
}
