"""Build both Lean executables alongside the Python modules in a platform wheel."""
from pathlib import Path
import shutil
import subprocess

from setuptools import setup
from setuptools.command.bdist_wheel import bdist_wheel
from setuptools.command.build_py import build_py


class BuildNative(build_py):
    def run(self):
        super().run()
        out = Path(self.build_lib, "newfoundjson", "bin")
        out.mkdir(parents=True, exist_ok=True)
        for folder, binary in [("native", "nfj"), ("research/output-size", "nfj-size-core")]:
            subprocess.run(["bash", "build.sh"], cwd=folder, check=True)
            shutil.copy2(Path(folder, binary), out / binary)
        prefix = subprocess.check_output(["lean", "--print-prefix"], cwd="native", text=True)
        for name in ["LICENSE", "LICENSES"]:
            shutil.copyfile(Path(prefix.strip(), name), out / ("Lean-" + name))


class PlatformWheel(bdist_wheel):
    def finalize_options(self):
        super().finalize_options()
        self.root_is_pure = False

    def get_tag(self):
        # Subprocesses use the host OS and architecture, but no Python ABI.
        return "py3", "none", super().get_tag()[2]


setup(cmdclass={"build_py": BuildNative, "bdist_wheel": PlatformWheel})
