# Cryptographic Timestamp Proof — paper_effective-phase-space-que (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_effective-phase-space-que (v3)`
- **Proof Package Generated:** `2026-12-26 07:40:28 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `97d07c548101633f189989a0d78752df623ce10512c5fe438f1d3c31b0524901`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-26 07:40:22 UTC** (signed by DigiCert, serial `0xBC52FA25CC35E033D52D9003CFE181E0`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-26 07:40 UTC** (3 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `effective_phase_space_que_v3.pdf` | 911,724 | `8a3c783064f2533ec3db3ac8dfebf129979df23ae0214cbf32eb5f98432e61c8` |
| `effective_phase_space_que_v3.tex` | 157,521 | `36bf4624c5f14e81d786cba37147f050c59753193ce2bb4027ea45963d393806` |
| `effective_phase_space_que_v3_source.zip` | 48,756 | `b42692505d5b436617c98424dea3916b020796224e614a5439e25f43f4cb5027` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `97d07c548101633f189989a0d78752df623ce10512c5fe438f1d3c31b0524901`) at **`2026-12-26 07:40:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `effective_phase_space_que_v3.pdf.tsr` certifies `effective_phase_space_que_v3.pdf` (SHA-256 `8a3c783064f2533ec3db3ac8dfebf129979df23ae0214cbf32eb5f98432e61c8`) at **`2026-12-26 07:40:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `97d07c548101633f189989a0d78752df623ce10512c5fe438f1d3c31b0524901`) — **Pending Bitcoin confirmation — submitted 2026-12-26 07:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `effective_phase_space_que_v3.pdf.ots` certifies `effective_phase_space_que_v3.pdf` (SHA-256 `8a3c783064f2533ec3db3ac8dfebf129979df23ae0214cbf32eb5f98432e61c8`) — **Pending Bitcoin confirmation — submitted 2026-12-26 07:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25648357
- **GitHub:** https://github.com/david44hello/paper_effective-phase-space-que/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25648357`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_effective-phase-space-que/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_effective-phase-space-que`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_effective-phase-space-que (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `effective_phase_space_que_v3.pdf` and `effective_phase_space_que_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
