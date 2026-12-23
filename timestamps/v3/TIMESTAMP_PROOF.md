# Cryptographic Timestamp Proof — paper_icosahedral-wreath-twists-elliptic-symmetric-squares (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_icosahedral-wreath-twists-elliptic-symmetric-squares (v3)`
- **Proof Package Generated:** `2026-12-23 14:35:56 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `65baf88ea89d563a84e4d0cf438f717246537f3491764aef6a33e2ad62a0a068`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 14:35:54 UTC** (signed by DigiCert, serial `0xB0931F7F4D1ADC01D766B3D99E4FCEAC`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 14:35 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `icosahedral_wreath_twists_elliptic_symmetric_squares_v3_frozen.pdf` | 581,910 | `8994d277d95c4cf577f96e086619bbf1180da3e7336aff40f109a761bbcbf039` |
| `icosahedral_wreath_twists_elliptic_symmetric_squares_v3_source.zip` | 45,335 | `6cecc9739202759ac221c0df2167dc7110c918b084be6ae81b6a7245da74224d` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `65baf88ea89d563a84e4d0cf438f717246537f3491764aef6a33e2ad62a0a068`) at **`2026-12-23 14:35:54 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `icosahedral_wreath_twists_elliptic_symmetric_squares_v3_frozen.pdf.tsr` certifies `icosahedral_wreath_twists_elliptic_symmetric_squares_v3_frozen.pdf` (SHA-256 `8994d277d95c4cf577f96e086619bbf1180da3e7336aff40f109a761bbcbf039`) at **`2026-12-23 14:35:54 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `65baf88ea89d563a84e4d0cf438f717246537f3491764aef6a33e2ad62a0a068`) — **Pending Bitcoin confirmation — submitted 2026-12-23 14:35 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `icosahedral_wreath_twists_elliptic_symmetric_squares_v3_frozen.pdf.ots` certifies `icosahedral_wreath_twists_elliptic_symmetric_squares_v3_frozen.pdf` (SHA-256 `8994d277d95c4cf577f96e086619bbf1180da3e7336aff40f109a761bbcbf039`) — **Pending Bitcoin confirmation — submitted 2026-12-23 14:35 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25568493
- **GitHub:** https://github.com/david44hello/paper_icosahedral-wreath-twists-elliptic-symmetric-squares/tree/v3
- **Wayback Machine** (`https://zenodo.org/records/25568493`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_icosahedral-wreath-twists-elliptic-symmetric-squares/tree/v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_icosahedral-wreath-twists-elliptic-symmetric-squares`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `icosahedral_wreath_twists_elliptic_symmetric_squares_v3_frozen.pdf` and `icosahedral_wreath_twists_elliptic_symmetric_squares_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
