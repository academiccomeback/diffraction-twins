"""Check the proof index against the source tree. Optionally regenerate it in Lean."""
from pathlib import Path
import os
import re
from lean_fresh import check as check_fresh
from lean_statements import check as check_statements
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
LOGS = ROOT / "results" / "lean"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def validate(data):
    modules, declarations = set(), {}
    for row in data.splitlines():
        fields = row.split("\t")
        if fields[0] == "module" and len(fields) == 2:
            if fields[1] in modules:
                raise ValueError("duplicate module " + row)
            modules.add(fields[1])
        elif fields[0] == "theorem" and len(fields) == 4:
            _, module, name, deps = fields
            if module not in modules or name in declarations:
                raise ValueError("duplicate or unknown source " + row)
            if deps != "-" and not set(deps.split(",")) <= ALLOWED:
                raise ValueError("unexpected dependency " + row)
            declarations[name] = module
        else:
            raise ValueError("invalid index " + row)
    sources = {"Diffraction"} | {
        ".".join(p.relative_to(LEAN).with_suffix("").parts)
        for p in (LEAN / "Diffraction").rglob("*.lean")
    }
    if modules != sources:
        raise ValueError(f"source/import discrepancy {modules ^ sources}")
    forbidden = re.compile(r"\b(?:sorry|admit|axiom|native_decide|implemented_by|run_tac|run_cmd|unsafe)\b")
    for m in sorted(modules):
        p = LEAN.joinpath(*m.split(".")).with_suffix(".lean")
        if forbidden.search(p.read_text(encoding="utf8")):
            raise ValueError("review source marker in " + m)
    for name in ("Enumeration.result1", "Enumeration.minima_bounds", "Enumeration.minimizers",
                 "Enumeration.planar_direct", "Enumeration.classification",
                 "Enumeration.Survey.all_pairs", "Enumeration.Survey.all_classes",
                 "Enumeration.Records.planar_jobs", "Enumeration.Records.spatial_jobs",
                 "Enumeration.Records.recorded_counts", "Enumeration.Records.recorded_hits",
                 "Atlas.robust_iff", "Atlas.figure_one", "Atlas.figure_six", "Atlas.axes_mixed",
                 "Atlas.figure6_mixed", "Atlas.corner_example", "Atlas.plane_counts",
                 "Atlas.optical_iff", "Atlas.return_table", "Atlas.page25", "Atlas.exhaustive_returns",
                 "Atlas.working_iff", "Atlas.copy_states", "Atlas.copy_total", "Atlas.optical82",
                 "Atlas.matched82", "Atlas.matched146", "Atlas.matchedStates", "Atlas.split_sizes",
                 "Atlas.exclusion82", "Atlas.exclusion146", "Atlas.result82", "Atlas.result146",
                 "Atlas.Nearby.schedule", "Atlas.Nearby.overlap", "Atlas.same_toggles",
                 "Family.finite_width", "Family.finite_class", "Family.finite_table", "Family.all_hits",
                 "Family.orientation_total", "Family.small_mask_unique", "Family.small_seed",
                 "Family.RowRecord.profile_count", "Family.RowRecord.instrumentation",
                 "Volume.Check.plane_1_rounded", "Volume.Check.plane_64_rounded",
                 "Volume.Check.repeater_1_rounded", "Volume.Check.repeater_32_rounded",
                 "Volume.Reports.diagnostics", "Volume.Reports.maxima",
                 "Continuum.conductance_rescale", "Continuum.ratio_rescale",
                 "Continuum.exists_minimum", "Continuum.minimum_unique", "Continuum.stationary_iff",
                 "Continuum.current_eq", "Continuum.section_current_eq", "Continuum.section_ratio",
                 "Continuum.physical_solution", "Continuum.drive_minimum",
                 "Direct.changed_spectrum", "Direct.delete_tile", "Recovery.sites_power_iff",
                 "Recovery.Periodic.periodic_of_homometric", "Recovery.Periodic.Three.converse_fails",
                 "Recovery.comparison", "Recovery.pedestal_separates", "Recovery.external_point_box",
                 "Recovery.Levels.plane_margin", "Recovery.Levels.attained_margins",
                 "Continuum.sobolev_determinant", "Continuum.sobolev_weighted",
                 "Continuum.sobolev_enclosure", "Twelfth.single_insufficient",
                 "Twelfth.exact_recovery", "Twelfth.identify_toggle", "Twelfth.identify_clean",
                 "Twelfth.grid_optimal", "Twelfth.ambiguity", "Twelfth.grid_ambiguity",
                 "Twelfth.Four.separation", "Twelfth.Four.closest4", "Twelfth.Four.unique",
                 "Twelfth.Four.more_than_double", "Twelfth.OffGrid.margin_range",
                 "Twelfth.OffGrid.changed", "Twelfth.OffGrid.sharp", "Twelfth.OffGrid.outside",
                 "Twelfth.OffGrid.clean", "Twelfth.OffGrid.attained",
                 "Recovery.Cell.positive", "Recovery.Cell.stripe_eq",
                 "Recovery.Cell.rectangle_eq", "Recovery.Cell.translated",
                 "Recovery.Cell.square_field", "Recovery.Cell.reduced",
                 "Twelfth.Copies.cannot_locate", "Twelfth.Copies.single_fault",
                 "Twelfth.Copies.margins", "Twelfth.Copies.sharp", "Twelfth.Copies.unique_full",
                 "Recovery.Cone.universal", "Twelfth.Copies.off_order", "Twelfth.Copies.rectangular",
                 "Twelfth.Tenths.answer_count", "Twelfth.Tenths.separation", "Twelfth.Tenths.attained",
                 "Twelfth.Tenths.tolerance", "Twelfth.Tenths.tie", "Twelfth.Tenths.one_reading",
                 "Recovery.Shot.fixed_gain", "Recovery.Shot.fixed_budget",
                 *(f"Recovery.Shot.{design}_{n}" for design in ("plane", "forced", "repeater")
                   for n in (16, 64, 128, 2048)),
                 "Recovery.theorem2", "Family.theorem3", "Family.theorem4",
                 "Family.theorem5", "Continuum.theorem6", "Routing.theorem7",
                 "Recovery.theorem8", "Recovery.theorem9", "General.theorem11",
                 "General.grid_parseval", "General.sampling", "General.decode_correct",
                 "General.RationalColumns.field_iff", "General.RationalColumns.exists_field_good",
                 "General.RationalColumns.failure", "Direct.plane_gcd", "Family.within_percent",
                 "General.area_necessary", "General.one_change_rms",
                 "Returns.result10", "Returns.identify_coordinates",
                 "Returns.certifiedCount", "General.integral_parseval",
                 "Returns.spectra_three", "Returns.spectra_four",
                 "Margin.table", "Margin.sharp_thresholds",
                 "Double.identify", "Double.spectra",
                 "Enumeration.Manifest.coverage", "Enumeration.Manifest.spatial_split",
                 *(f"Continuum.Check.{pair}_{ratio}" for pair in ("plane", "strip", "long", "repeater")
                   for ratio in (1000, 1000000))):
        if "Diffraction." + name not in declarations:
            raise ValueError("missing proof " + name)
    return modules, declarations


def check(live=False):
    data = (LOGS / "index.txt").read_text(encoding="utf8")
    modules, declarations = validate(data)
    if live:
        cmd = ["lake", "env", "lean", "ProofAudit.lean"]
        print(">", *cmd, flush=True)
        current = subprocess.check_output(cmd, cwd=LEAN, env=os.environ, text=True, encoding="utf8")
        validate(current)
        if current != data:
            raise ValueError("the freshly computed dependency index differs")
    else:
        recorded = (LOGS / "modules-current.txt").read_text(encoding="utf8").splitlines()
        if sorted(recorded) != sorted("replaying " + m for m in modules):
            raise ValueError("module replay list differs")
        check_fresh()
        if "Build completed successfully" not in (LOGS / "build-current.txt").read_text(encoding="utf8"):
            raise ValueError("build transcript")
    check_statements(live)
    print("Live" if live else "Archived", "index agrees with", len(modules),
          "modules and", len(declarations), "public theorem entries.")


if __name__ == "__main__":
    check("--live" in sys.argv)
