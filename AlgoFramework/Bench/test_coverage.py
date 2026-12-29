"""Exercise missing-result detection without writing to any source or archive."""
import json
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

from Bench.coverage import (ROOT, check_modules, check_replays, check_theorems,
                            local_modules, theorem_inventory)
from Bench.generate import workloads
from Bench.history import verify


class CoverageTests(unittest.TestCase):
    def test_missing_client(self):
        modules = local_modules(ROOT)
        for name in ("Trials.RandomIndex", "Trials.Codec", "Bench.Cover", "FlowWakeAudit",
                     "Applications.GraphBuild", "Applications.Priorities", "Applications.Incidence",
                     "Applications.Partition", "Applications.Feasibility", "Bench.Separation"):
            with self.subTest(name=name):
                remaining = modules.copy()
                del remaining[name]
                with self.assertRaisesRegex(RuntimeError, name):
                    check_modules(remaining)

    def test_lost_result(self):
        key = ("Bench.Depth", "CursorDFS.tremaux")
        inventory = theorem_inventory((ROOT / "Bench/suite-theorems.txt").read_text())
        del inventory[key]
        with self.assertRaisesRegex(RuntimeError, "Missing theorem CursorDFS.tremaux"):
            check_theorems(inventory)
        inventory[key] = "0"
        with self.assertRaisesRegex(RuntimeError, "Changed theorem statement for CursorDFS.tremaux"):
            check_theorems(inventory)

    def test_missing_machine_theorem(self):
        inventory = theorem_inventory((ROOT / "Bench/suite-theorems.txt").read_text())
        for name in ("Applications.GraphInput.shortestHops", "Applications.GraphInput.tremaux"):
            with self.subTest(name=name):
                remaining = inventory.copy()
                del remaining["Applications.GraphBuild", name]
                with self.assertRaisesRegex(RuntimeError, "Missing theorem " + name):
                    check_theorems(remaining)

    def test_original_draft_is_the_regression_case(self):
        folder = ROOT / "Applications"
        self.assertEqual((folder / "Ancestors.lean").read_bytes(),
                         (folder / "logs/Ancestors/first.lean.txt").read_bytes())
        self.assertNotEqual((folder / "logs/Ancestors/status").read_text().strip(), "0")

    def test_replaced_case(self):
        clients = workloads()
        check_replays(clients)
        clients[0][1][0] = ([], [])
        with self.assertRaisesRegex(RuntimeError, "changed breadth"):
            check_replays(clients)

    def test_lost_first_attempt(self):
        with TemporaryDirectory() as temp:
            path = Path(temp) / "manifest.json"
            data = json.loads((ROOT / "Bench/history.json").read_text())
            data["attempts"].pop()
            path.write_text(json.dumps(data))
            with self.assertRaisesRegex(ValueError, "Unregistered client|Historical first-submission"):
                verify(manifest=path)


if __name__ == "__main__":
    unittest.main()
