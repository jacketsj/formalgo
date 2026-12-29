"""Submit exactly one draft without receiving compiler feedback."""
from pathlib import Path
import sys


def submit(folder, source):
    if not (folder / "TASK.md").is_file():
        raise ValueError("Run the copy in your disposable workspace")
    pending = folder / "pending"
    with pending.open("xb") as handle:
        handle.write(source)
    # Only a complete file is visible to the checker. Leave the first
    # link in place to exclude a second submission, even during checking.
    (folder / "Submission.lean").hardlink_to(pending)


if __name__ == "__main__":
    submit(Path(__file__).resolve().parent, sys.stdin.buffer.read())
    print("Received")
