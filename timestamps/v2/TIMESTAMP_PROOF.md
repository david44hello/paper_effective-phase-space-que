# Cryptographic Timestamp Proof — paper_effective-phase-space-que (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_effective-phase-space-que (v2)`
- **Proof Package Generated:** `2026-12-23 10:56:17 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `ec1f98ba56b016fdfd317db1106070c21622a1a62ef95747530f15cc77d5de64`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 10:56:16 UTC** (signed by DigiCert, serial `0x628412F9480A05283AF812050FF0D3B5`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 10:56 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `effective_phase_space_que_v2_frozen.pdf` | 953,831 | `58fddee0b66ba1938d7410c83303bcd3da6691acc4236dabbbc3b014a9b55732` |
| `effective_phase_space_que_v2.tex` | 159,162 | `7891bb9fb91b9414bb2d52f90d62579be492d6b4af3a773068a1bb52dfd574a1` |
| `effective_phase_space_que_v2_source.zip` | 49,387 | `eec0c38468a022b04bfdcbc4a8d524a909d91e260f0a786bb70528937b14dab8` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `ec1f98ba56b016fdfd317db1106070c21622a1a62ef95747530f15cc77d5de64`) at **`2026-12-23 10:56:16 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `effective_phase_space_que_v2_frozen.pdf.tsr` certifies `effective_phase_space_que_v2_frozen.pdf` (SHA-256 `58fddee0b66ba1938d7410c83303bcd3da6691acc4236dabbbc3b014a9b55732`) at **`2026-12-23 10:56:16 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `ec1f98ba56b016fdfd317db1106070c21622a1a62ef95747530f15cc77d5de64`) — **Pending Bitcoin confirmation — submitted 2026-12-23 10:56 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `effective_phase_space_que_v2_frozen.pdf.ots` certifies `effective_phase_space_que_v2_frozen.pdf` (SHA-256 `58fddee0b66ba1938d7410c83303bcd3da6691acc4236dabbbc3b014a9b55732`) — **Pending Bitcoin confirmation — submitted 2026-12-23 10:56 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25561991
- **GitHub:** https://github.com/david44hello/paper_effective-phase-space-que/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25561991`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_effective-phase-space-que/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_effective-phase-space-que`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_effective-phase-space-que (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `effective_phase_space_que_v2_frozen.pdf` and `effective_phase_space_que_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
