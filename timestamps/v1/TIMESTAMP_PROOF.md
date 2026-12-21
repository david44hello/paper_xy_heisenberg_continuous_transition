# Cryptographic Timestamp Proof — paper_xy_heisenberg_continuous_transition (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_xy_heisenberg_continuous_transition (v1)`
- **Proof Package Generated:** `2026-12-21 10:44:42 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `5dbfcb3754416d473f4a29d8ecbe81e3edfe677a6f15348c57bdd04b19c9f706`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-21 10:44:36 UTC** (signed by DigiCert, serial `0x15FC3EB13FCD094A46391BFD59858504`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-21 10:44 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `xy_heisenberg_continuous_transition_v1.pdf` | 515,560 | `dcf2785be445f03660ec74ab3fe032260d032afd665029672d321b8284aa81be` |
| `xy_heisenberg_continuous_transition_v1.tex` | 105,226 | `9c2a3b9730e86a9e0eb659c53e00c04ffa1b7634680a511922d226c284cbb1d6` |
| `xy_heisenberg_continuous_transition_v1_source.zip` | 36,979 | `f02d73630d5508fc6ae5e77e1a0c37b0523e9d23358b0aa9c3ba39b49deb17d4` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `5dbfcb3754416d473f4a29d8ecbe81e3edfe677a6f15348c57bdd04b19c9f706`) at **`2026-12-21 10:44:36 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `xy_heisenberg_continuous_transition_v1.pdf.tsr` certifies `xy_heisenberg_continuous_transition_v1.pdf` (SHA-256 `dcf2785be445f03660ec74ab3fe032260d032afd665029672d321b8284aa81be`) at **`2026-12-21 10:44:36 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `5dbfcb3754416d473f4a29d8ecbe81e3edfe677a6f15348c57bdd04b19c9f706`) — **Pending Bitcoin confirmation — submitted 2026-12-21 10:44 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `xy_heisenberg_continuous_transition_v1.pdf.ots` certifies `xy_heisenberg_continuous_transition_v1.pdf` (SHA-256 `dcf2785be445f03660ec74ab3fe032260d032afd665029672d321b8284aa81be`) — **Pending Bitcoin confirmation — submitted 2026-12-21 10:44 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25484460
- **GitHub:** https://github.com/david44hello/paper_xy_heisenberg_continuous_transition/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25484460`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_xy_heisenberg_continuous_transition/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_xy_heisenberg_continuous_transition`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_xy_heisenberg_continuous_transition (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `xy_heisenberg_continuous_transition_v1.pdf` and `xy_heisenberg_continuous_transition_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
