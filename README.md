# Quantum Entanglement

An independent Lean 4 library for separability criteria, entanglement witnesses, and nonlocal correlations.

The initial concept and ordinary consumer exercise the pinned Qatlib interfaces. Paper implementation records are added after formal verification.

## Paper intake

The [intake](workflow/intake.json) assigns 929 works to 117 paper batches.
Batch 118 checks the completed inventory. Field and paper ordinals follow
the original corpus. The [source roster](workflow/batch-roster.json)
records each frozen batch's reading order, versioned originals, SHA-256
digests, and proof targets.

Use the [repository issues](https://github.com/Agony5757/QatlibQuantumEntanglement/issues) for the full plan,
active batch, and verification receipts.

```bash
batch=40
python3 -B scripts/fetch_papers.py --check
python3 -B scripts/fetch_papers.py --list --batch "$batch"
python3 -m venv .venv
. .venv/bin/activate
python -m pip install 'qatlas-cli==0.34.0'
python -B scripts/fetch_papers.py --download paper-cache --batch "$batch"
```

Set `batch` to the desired batch number. The downloader uses
`qatlas parser <version> -o <directory>` and can retrieve the same PDF
from its fixed arXiv URL. Each successful download must match the recorded
SHA-256. Raw PDFs belong in the local cache. The source receipts are kept in
[`workflow/source-receipts/`](workflow/source-receipts/).

## Verification

Lean 4.35.0 and the Qatlib revision are recorded in
[`workflow/baseline.json`](workflow/baseline.json). The read-only GitHub Actions
workflow builds the library, audits its axiom closure, evaluates the ordinary
consumer and compares generated Metadata v4. The source and proof checks run
independently.
