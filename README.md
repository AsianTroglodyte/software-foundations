# software-foundations

## Working on `Basics.v` and `Induction.v`

The answer files live at the repository root. The course tests remain in `lf/`.

From this directory, use Make to compile and run the corresponding course
checks. Each test target first compiles its answer file, then compiles the test
file from `lf/` against that answer:

```sh
make BasicsTest.vo
make InductionTest.vo
```

To run both checks:

```sh
make check
```

The Makefile maps the repository root to Rocq's `LF` namespace. The test files
stay under `lf/`, and their compiled `.vo` files are written to the repository
root. Rocq's generated build files are ignored by Git.
