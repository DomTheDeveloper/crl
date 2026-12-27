#!/usr/bin/env python3

import os
import subprocess
import hashlib

# Function to record OS, Python, BLAS/LAPACK, package versions and hardware
def record_environment():
    env_info = {
        "OS": os.uname().sysname,
        "Python": os.popen("python3 --version").read().strip(),
        "BLAS/LAPACK": os.popen("python3 -c 'import numpy; print(numpy.show_config())'").read().strip(),
        "Hardware": os.popen("lscpu").read().strip()
    }
    with open("environment_info.txt", "w") as f:
        f.write(str(env_info))

# Function to run the reproduction workflow
def run_workflow():
    subprocess.run(["python3", "reproduction_script.py"])

# Function to calculate SHA-256 digests
def calculate_sha256(file_path):
    sha256_hash = hashlib.sha256()
    with open(file_path, "rb") as f:
        for byte_block in iter(lambda: f.read(4096), b""):
            sha256_hash.update(byte_block)
    return sha256_hash.hexdigest()

# Main function
if __name__ == "__main__":
    record_environment()
    run_workflow()
    # Calculate SHA-256 for generated files
    generated_files = ["output.csv", "output.json"]
    for file in generated_files:
        if os.path.exists(file):
            with open(f"{file}.sha256", "w") as f:
                f.write(f"{calculate_sha256(file)} {file}")
