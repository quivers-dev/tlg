# Releasing a version

## What runs before a release?

On a pull request, this repository checks the public module list and local
documentation links, runs the literate examples and tests, and runs any Python
comparisons in `checks/`. The checks run on Linux and macOS. They use the
dependency commits in `.github/qvr-ci.toml` so that they can run before a
dependency has a registry release. The path overrides exist in a temporary
directory. The repository's manifest continues to name its registry dependencies.

Choose **Check the manifest against released dependencies** when running
the workflow manually to test the actual dependency declarations. This checks
`qvr lock`, `qvr fetch`, `qvr build --offline` and the package tests against the
currently available registry versions. The release workflow repeats this check.

## What happens when I publish a GitHub release?

1. Confirm the dependencies are available in the registry, then set the version
   in `qvr.toml` and merge the change to `main`.
2. Publish a stable GitHub release with the tag `vMAJOR.MINOR.PATCH` at that
   commit. The checks compare the tag, event commit and manifest, then plan
   the publication using the public registry.
3. Inspect the planned source commit, version and documentation link. Approve
   the `package-index` deployment in GitHub Actions if they are correct.
4. The publisher writes the version and, if the package needs a short name,
   requests a grant. Review that request in the Quivers index. The release
   workflow verifies the publisher-qualified version with a fresh consumer
   and an offline build.

For these packages, release and grant `grammar` before `categorial`. Both
must be available before releasing `ccg` and `tlg`. `mg` depends only on `grammar`.
A missing credential or grant does not change an existing version.
If a run stops after writing the version, rerun it from GitHub. The
workflow compares the existing record with the same commit and resumes the
remaining steps. For a bad release, yank the version and publish a fix under
a new version.


## Recover an interrupted publication

If a stable release passed its registry preflight and stopped during the
protected publication, the current workflow can prepare a plan for that
original release. From a checked commit on `main` that contains this
workflow, create and push a helper tag named
`vMAJOR.MINOR.PATCH-publish-recovery`. Leave the stable tag and its GitHub
release in place. If a workflow correction requires a new helper tag, use
`vMAJOR.MINOR.PATCH-r2-publish-recovery` without moving the first helper.
Dispatch the check workflow on the helper tag with the original interrupted
run's ID.

```sh
gh workflow run check.yml --ref v1.2.3-publish-recovery -f recover_release_run=12345678
```

The job checks the original release, its commit, the registry preflight
and the interrupted publication. Review the new plan and approve the
`package-index` deployment. The publisher consumes that plan and a fresh
consumer verifies the original release pins. The helper tag does not
need a GitHub release.

## Which credential does GitHub need?

Create `QVR_ATPROTO_APP_PASSWORD` as a **secret** in the `package-index`
environment. Use a dedicated app password for the configured publishing
account. In the GitHub environment settings, require a maintainer's review
and allow only version tags. The publish step is the only step that receives
the password. Avoid `pull_request_target` and keep the default workflow token
read-only. The QVR documentation has [details on how the index grants names](https://quivers.dev/reference/qvr/packages/#publish-and-grant-a-name).

To adapt the workflow, set the repository, branch, publisher DID and index DID
in `.github/qvr-ci.toml`. Set `QVR_ATPROTO_IDENTIFIER` to the publishing
account's handle in the workflow and record the Git commit of each dependency
that the source checks use. The published version continues to use the
registry dependencies declared in `qvr.toml`.
