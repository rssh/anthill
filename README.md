# Anthill

Anthill is a specification language. You describe a domain model with algebraic
definitions and logical rules, state the properties you need, and have them proved.

**Introduction, examples and papers: <https://rssh.github.io/anthill-site/>**

There is no release ready for external use yet, and the language is still changing.

## Build

You need Rust, Node.js with npm, and a C compiler. In a fresh checkout:

```bash
cd tree-sitter-anthill
npm ci --ignore-scripts
npm rebuild tree-sitter-cli
npm run generate
cd ../rustland
cargo build
```

This builds the command `rustland/target/debug/anthill`. [BUILD.md](BUILD.md) has the
details, the tests and the Scala build.

## Try it

From the root of the repository, find every way to colour the map of Australia with
three colours:

```bash
rustland/target/debug/anthill query -p examples/classic-mini/map-colouring \
  -i 'classic.mapcolouring.*' 'colouring(?wa, ?nt, ?sa, ?q, ?nsw, ?v)'
```

Proofs also need the [Z3](https://github.com/Z3Prover/z3) solver on your `PATH`.

## What is where

| | |
|---|---|
| [docs/kernel-language.md](docs/kernel-language.md) | the language specification |
| [stdlib/anthill](stdlib/anthill) | the standard library |
| [examples](examples) | examples, from logic puzzles to drones |
| [rustland](rustland) | the main implementation, in Rust |
| [scaland](scaland) | a second implementation, in Scala 3 |
| [tree-sitter-anthill](tree-sitter-anthill) | the grammar |
| [docs/proposals](docs/proposals) | language proposals |
| [anthill-todo](anthill-todo) | the project's work items, kept in Anthill itself |

## License

[Apache License 2.0](LICENSE). See also [NOTICE](NOTICE).

## Contact

We are looking for industrial partners and research collaborators. See
[Collaborate](https://rssh.github.io/anthill-site/collaborate/).
