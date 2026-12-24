{
  description = "cwtch: CDDL in Lean, with verified tooling";

  # Prebuilt lean-tui / lean-prism binaries (otherwise they build from source).
  # Nix asks before using a substituter declared by a flake.
  nixConfig = {
    extra-substituters = [ "https://wvhulle.cachix.org" ];
    extra-trusted-public-keys = [ "wvhulle.cachix.org-1:heXx8DZMiRsKUx6l1TxNoF+Nmtmz66QEdsonQzc1ir0=" ];
  };

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";

    # Lean-Prism: a language-server plugin that computes proof graphs.
    # It supports exactly one Lean version per branch; `main` is v4.35.0,
    # which is why ./lean-toolchain is pinned there.
    lean-prism.url = "git+https://codeberg.org/wvhulle/lean-prism?ref=main";

    # lean-tui: a terminal front-end for Lean-Prism.
    lean-tui = {
      url = "git+https://codeberg.org/wvhulle/lean-tui?ref=main";
      inputs.lean-prism.follows = "lean-prism";
    };
  };

  outputs = { self, nixpkgs, lean-prism, lean-tui }:
    let
      systems = [ "x86_64-linux" "aarch64-linux" "x86_64-darwin" "aarch64-darwin" ];
      forAllSystems = f: nixpkgs.lib.genAttrs systems (s: f s nixpkgs.legacyPackages.${s});
      # lean-tui is packaged for Linux, lean-prism for x86_64-linux only;
      # on other systems the shell just leaves them out.
      optionalPkg = flake: name: system:
        nixpkgs.lib.optional ((flake.packages or { }) ? ${system}) flake.packages.${system}.${name};
      # What building cwtch reads.
      cwtchFiles = nixpkgs.lib.fileset.unions [
        ./lakefile.toml
        ./lake-manifest.json
        ./lean-toolchain
        ./Main.lean
        ./Cwtch.lean
        ./Cwtch
      ];
    in {
      # The cwtch command-line tool: `nix build`, `nix run . -- <args>`.
      # It builds with nixpkgs' Lean rather than elan, so nixpkgs' lean4 must
      # match ./lean-toolchain (the build checks this). The project has no
      # Lake dependencies, so nothing is fetched at build time.
      packages = forAllSystems (system: pkgs: rec {
        default = cwtch;
        cwtch = pkgs.stdenv.mkDerivation {
          pname = "cwtch";
          # The version is lakefile.toml's, as `cwtch --version` prints it.
          version = (builtins.fromTOML (builtins.readFile ./lakefile.toml)).version;
          src = nixpkgs.lib.fileset.toSource {
            root = ./.;
            fileset = cwtchFiles;
          };
          nativeBuildInputs = [ pkgs.lean4 ];
          buildPhase = ''
            runHook preBuild
            toolchain="leanprover/lean4:v${pkgs.lean4.version}"
            if [ "$(cat lean-toolchain)" != "$toolchain" ]; then
              echo "lean-toolchain is $(cat lean-toolchain), but nixpkgs has $toolchain" >&2
              exit 1
            fi
            export HOME=$TMPDIR
            lake build cwtch
            runHook postBuild
          '';
          installPhase = ''
            runHook preInstall
            install -Dm755 .lake/build/bin/cwtch $out/bin/cwtch
            runHook postInstall
          '';
          meta = {
            description = "CDDL in Lean, with verified tooling";
            mainProgram = "cwtch";
          };
        };
      });

      # `nix flake check`: the package, built with the tests and the examples
      # they read, running `lake test`.
      checks = forAllSystems (system: pkgs: {
        default = self.packages.${system}.cwtch.overrideAttrs (old: {
          pname = "cwtch-tests";
          src = nixpkgs.lib.fileset.toSource {
            root = ./.;
            fileset = nixpkgs.lib.fileset.unions [
              cwtchFiles
              ./CwtchTest.lean
              ./CwtchTest
              ./example
            ];
          };
          buildPhase = builtins.replaceStrings [ "lake build cwtch" ] [ "lake test" ] old.buildPhase;
          installPhase = "touch $out";
        });
      });

      # elan reads ./lean-toolchain and fetches the pinned Lean release,
      # so Lake stays in charge of the toolchain.
      devShells = forAllSystems (system: pkgs: {
        default = pkgs.mkShell {
          # nodejs provides npx, which runs the Bismuth MCP server.
          # hyperfine and jq run the benchmarks in bench/.
          packages = [ pkgs.elan pkgs.nodejs pkgs.hyperfine pkgs.jq ]
            ++ optionalPkg lean-tui "lean-tui" system
            ++ optionalPkg lean-prism "lean-prism" system;
          # The Unicode Character Database, which scripts/GenUnicode.lean reads
          # to generate Cwtch/Unicode.lean.
          UNICODE_DATA = "${pkgs.unicode-character-database}/share/unicode";
        };
      });
    };
}
