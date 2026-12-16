# Quantum entanglement and nonlocality

[简体中文](README.zh.md) · [Plan #77](https://github.com/quantum-atlas-ai/QatlibQuantumEntanglement/issues/77) · [Ledger #78](https://github.com/quantum-atlas-ai/QatlibQuantumEntanglement/issues/78) · [Apache-2.0](LICENSE) · [NOTICE](NOTICE)

This library covers separability criteria, entanglement witnesses and nonlocality. The [paper index](metadata/papers.json) contains 318 records. Some cover selected results only. Each record describes its scope and open obligations.

We formalize original research papers. Reviews, surveys, tutorials, lecture notes and textbooks help locate primary sources. They remain available for citation and do not count as new formalization targets.

Build this domain library independently. Qatlib provides common definitions, algorithm interfaces and Zoo papers. Domain-specific results and their evidence live here. Consult Metadata for references without installing other domain repositories. [Optional certificates](https://github.com/quantum-atlas-ai/qatlib-certificates) are available separately.

The [version lock](workflow/baseline.json) pairs Qatlib v2026.12.10 with Metadata v2026.12.10 (schema v4).

## Using a result

Install [elan](https://github.com/leanprover/elan) and work in the repository root. Use the pinned [Lean toolchain](lean-toolchain) and [Lake manifest](lake-manifest.json). The only direct package dependency is [Qatlib](https://github.com/quantum-atlas-ai/qatlib).

```sh
python3 -B scripts/check.py plan --target QatlibQuantumEntanglement.Papers.BlochSep25.ProductMixture
python3 -B scripts/check.py cache --target QatlibQuantumEntanglement.Papers.BlochSep25.ProductMixture
lake build +QatlibQuantumEntanglement.Papers.BlochSep25.ProductMixture
```

```lean
import QatlibQuantumEntanglement.Papers.BlochSep25.ProductMixture
```

[Consumer example](verification/B21Batch01Consumer.lean) · For a normalized two-qubit pure state, the determinant after partial transposition is minus the fourth power of half the concurrence.

## Pinned papers

The [source roster](workflow/batch-roster.json) records the selected editions. From the repository root, use Python 3.11 or later to list and download the same selection. The downloader verifies SHA-256 digests.

```sh
python3 -m venv ../QatlibQuantumEntanglement-paper-tools
. ../QatlibQuantumEntanglement-paper-tools/bin/activate
python -m pip install 'qatlas-cli==0.34.0'
python -B scripts/fetch_papers.py --check
python -B scripts/fetch_papers.py --list --batch 40
python -B scripts/fetch_papers.py --download ../QatlibQuantumEntanglement-papers --batch 40
```

## Full verification

The first build also prepares locked upstream dependencies. For library-wide verification, use the commands below. The full set of checks is in [GitHub Actions](.github/workflows/verify.yml).

```sh
python3 -B scripts/check.py lint
python3 -B scripts/check.py cache
lake build
python3 -B scripts/check.py audit
lake --no-build lean verification/B21Batch01Consumer.lean
```

[Upstream pins](workflow/baseline.json) · [Metadata v4](metadata/manifest.json) · [Qatlib](https://github.com/quantum-atlas-ai/qatlib)
