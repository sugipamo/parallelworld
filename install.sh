#!/bin/sh
# Install the pw executable (parallelworld), for Linux x86_64:
#
#     curl -fsSL https://raw.githubusercontent.com/sugipamo/parallelworld/main/install.sh | sh
#     curl -fsSL https://raw.githubusercontent.com/sugipamo/parallelworld/main/install.sh | sh -s -- v0.19.26
#
# It takes the latest published release (or the one named), checks the download against the
# SHA-256 that release names, and puts it at ~/.local/bin/pw (PW_INSTALL_DIR to put it elsewhere).
# Nothing else is installed; to remove it, delete that one file. Lean is not installed: only a
# declaration with a definition needs it (ci/lean.sh in a checkout fetches it).
set -eu

repo=sugipamo/parallelworld
base=${PW_RELEASES:-https://github.com/$repo/releases}
dest=${PW_INSTALL_DIR:-$HOME/.local/bin}
want=${1:-}

say() { echo "install.sh: $*" >&2; }
[ "$(uname -s)" = Linux ] || { say "pw is for Linux only, not $(uname -s)"; exit 1; }
[ "$(uname -m)" = x86_64 ] || { say "pw is published for x86_64 only, not $(uname -m) (on other Linux machines, build it: cargo install --path rust in a checkout)"; exit 1; }
for tool in curl sha256sum; do
    command -v "$tool" >/dev/null 2>&1 || { say "$tool is needed"; exit 1; }
done

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
case "$want" in
    "") where="$base/latest/download" ;;
    v*) where="$base/download/$want" ;;
    *) where="$base/download/v$want" ;;
esac
curl -fsSL -o "$work/release.txt" "$where/release.txt" || { say "no release at $where"; exit 1; }
field() { sed -n "s/^$1=//p" "$work/release.txt" | head -n 1; }
version=$(field version)
sum=$(field sha256)
[ -n "$version" ] && [ -n "$sum" ] || { say "$where/release.txt does not name a version and a SHA-256"; exit 1; }

curl -fsSL -o "$work/pw" "$base/download/v$version/pw-$version-linux-x86_64" || { say "the executable of v$version could not be downloaded"; exit 1; }
echo "$sum  $work/pw" | sha256sum -c --quiet || { say "the download is not the executable v$version names (SHA-256 differs); nothing was installed"; exit 1; }
chmod +x "$work/pw"
"$work/pw" version | grep -qx "parallelworld $version" || { say "the download does not say it is v$version; nothing was installed"; exit 1; }

mkdir -p "$dest"
mv "$work/pw" "$dest/pw"
echo "installed pw $version at $dest/pw"
case ":$PATH:" in
    *":$dest:"*) ;;
    *) echo "$dest is not on PATH: add it (for example: export PATH=\"$dest:\$PATH\" in ~/.profile)" ;;
esac
echo "Next, in the repository to look after: pw start"
