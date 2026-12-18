#!/usr/bin/env bash
# Build bubblewrap 0.12.0 from the pinned upstream tarball and print the path
# of the bwrap binary. Used by the CI comparator job, which sets COMPARATOR_BWRAP
# to the printed path. The distribution package is not used: 0.12.0 is the
# first release that fixes GHSA-pxhw-h44j-8pfx.
#
# On kernels that restrict unprivileged user namespaces through AppArmor
# (kernel.apparmor_restrict_unprivileged_userns=1, the Ubuntu 24.04 default),
# a profile that grants only `userns` to this binary path is loaded.
set -euo pipefail

BWRAP_VERSION="0.12.0"
BWRAP_SHA256="9760d007363e3abba7c747489910f9f82d9fca53ba3bd3282e396fa3c97a3314"
PREFIX="${1:?usage: install_bwrap.sh <absolute-install-dir>}"
case "$PREFIX" in
  /*) ;;
  *) echo "install_bwrap: install directory must be absolute" >&2; exit 2 ;;
esac
if [[ "$PREFIX" =~ [[:space:]] ]]; then
  echo "install_bwrap: install directory must not contain whitespace" >&2
  exit 2
fi

mkdir -p "$PREFIX"
PREFIX="$(cd "$PREFIX" && pwd -P)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

curl --fail --location --silent --show-error --proto '=https' --tlsv1.2 \
  --output "$work/bubblewrap.tar.xz" \
  "https://github.com/containers/bubblewrap/releases/download/v${BWRAP_VERSION}/bubblewrap-${BWRAP_VERSION}.tar.xz"
echo "${BWRAP_SHA256}  $work/bubblewrap.tar.xz" | sha256sum --check --quiet
tar -xJf "$work/bubblewrap.tar.xz" -C "$work"
(
  cd "$work/bubblewrap-${BWRAP_VERSION}"
  meson setup build -Dselinux=disabled -Dman=disabled -Dbash_completion=disabled \
    -Dzsh_completion=disabled -Dtests=false >/dev/null
  ninja -C build >/dev/null
)
install -m 0755 "$work/bubblewrap-${BWRAP_VERSION}/build/bwrap" "$PREFIX/bwrap"

if [ "$(sysctl -n kernel.apparmor_restrict_unprivileged_userns 2>/dev/null || echo 0)" = 1 ]; then
  if ! command -v apparmor_parser >/dev/null; then
    echo "install_bwrap: userns is AppArmor-restricted and apparmor_parser is missing" >&2
    exit 1
  fi
  profile="/etc/apparmor.d/comparator-bwrap"
  printf '%s\n' 'abi <abi/4.0>,' 'include <tunables/global>' \
    "profile comparator-bwrap $PREFIX/bwrap flags=(unconfined) {" '  userns,' '}' \
    | sudo tee "$profile" >/dev/null
  sudo apparmor_parser -r "$profile"
fi

"$PREFIX/bwrap" --version >&2
echo "$PREFIX/bwrap"
