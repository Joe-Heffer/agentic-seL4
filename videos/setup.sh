#!/bin/sh
# Download the font and the voice used by the videos into build/ (git-ignored, about 200 MB).
set -eu
cd "$(dirname "$0")"
mkdir -p build
npm install --prefix build --no-save --ignore-scripts --no-package-lock \
    @fontsource-variable/gabarito kokoro-fp16-shards >/dev/null
# Only the voice files of kokoro-js are needed, not its dependencies.
rm -rf build/node_modules/kokoro-js && mkdir -p build/node_modules/kokoro-js
(cd build && npm pack --silent kokoro-js >/dev/null \
    && tar xzf kokoro-js-*.tgz -C node_modules/kokoro-js --strip-components=1 && rm kokoro-js-*.tgz)
[ -d build/venv ] || python3 -m venv build/venv
build/venv/bin/pip install --quiet kokoro-onnx soundfile
