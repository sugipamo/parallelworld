#!/bin/sh
# Has the version been raised wherever the executable's source changed?
#
#     ci/version-bumped.sh
#
# The release workflow publishes each version once, from main. If the source compiled into the
# executable (ci/pw.sh --source-digest) is no longer the source rust/release.txt names, and the
# version in rust/Cargo.toml is published already from other source, then a push to main will fail
# to release: the version has to be raised (rust/Cargo.toml and CHANGES.md). This says so before
# then, on any branch. Exit 1 if the version has to be raised; 0 otherwise (also when the published
# release cannot be fetched: that is for the release workflow to find).
set -eu
here=$(cd "$(dirname "$0")/.." && pwd)
digest=$("$here/ci/pw.sh" --source-digest)
named=$(sed -n 's/^source=//p' "$here/rust/release.txt" 2>/dev/null | head -n 1)
version=$(sed -n 's/^version = "\(.*\)"/\1/p' "$here/rust/Cargo.toml" | head -n 1)
[ "$digest" = "$named" ] && { echo "version-bumped: the source is the one v$(sed -n 's/^version=//p' "$here/rust/release.txt") was built from"; exit 0; }
published=$(curl -fsSL "${PW_RELEASES:-https://github.com/sugipamo/parallelworld/releases}/download/v$version/release.txt" 2>/dev/null \
            | sed -n 's/^source=//p' | head -n 1) || true
if [ -n "$published" ] && [ "$published" != "$digest" ]; then
    echo "version-bumped: the executable's source changed, but v$version is published already from other source: raise the version (rust/Cargo.toml, CHANGES.md)" >&2
    exit 1
fi
echo "version-bumped: v$version is not published yet${published:+ (or is this source)}: it will be released as such"
