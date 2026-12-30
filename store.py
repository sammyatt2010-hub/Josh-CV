"""Remembers Josh's profile, shortlist and applications. Saves to a private GitHub repo, or to a local file for testing."""
import base64
import json
import os
from typing import Any, Dict, Optional, Tuple

import requests


class Store:
    def __init__(self, token: str = "", repo: str = "", path: str = "job_finder.json", branch: str = "main",
                 local_path: str = ".job_finder.json") -> None:
        self.token, self.repo, self.path, self.branch, self.local_path = token, repo, path, branch, local_path
        self.last_error: Optional[str] = None

    @property
    def permanent(self) -> bool:
        return bool(self.token and self.repo)

    def _url(self) -> str:
        return f"https://api.github.com/repos/{self.repo}/contents/{self.path}"

    def _headers(self) -> Dict[str, str]:
        return {"Authorization": f"Bearer {self.token}", "Accept": "application/vnd.github+json",
                "X-GitHub-Api-Version": "2022-11-28"}

    @staticmethod
    def _describe(code: int) -> str:
        return {401: "GitHub rejected the token. Check GITHUB_TOKEN in Secrets.",
                403: "The GitHub token needs 'Contents: Read and write' on the data repo.",
                404: "GitHub can't find the data repo. Check GITHUB_REPO, and that the token covers it.",
                }.get(code, f"GitHub returned an error ({code}).")

    def _read(self) -> Tuple[Dict[str, Any], Optional[str]]:
        if not self.permanent:
            try:
                with open(self.local_path, encoding="utf-8") as fh:
                    return json.load(fh), None
            except (FileNotFoundError, json.JSONDecodeError):
                return {}, None
        r = requests.get(self._url(), headers=self._headers(), params={"ref": self.branch}, timeout=12)
        if r.status_code == 404:
            repo = requests.get(f"https://api.github.com/repos/{self.repo}", headers=self._headers(), timeout=12)
            if repo.status_code == 200:
                return {}, None  # First run: the file is created on the first save
            raise RuntimeError(self._describe(404))
        if r.status_code != 200:
            raise RuntimeError(self._describe(r.status_code))
        body = r.json()
        raw = base64.b64decode(body.get("content") or b"").decode("utf-8-sig").strip()
        if not raw and body.get("size", 0) > 0:  # GitHub leaves content out of files over 1 MB
            raise RuntimeError("The saved data file has grown too big for GitHub to return.")
        try:
            data = json.loads(raw) if raw else {}
        except json.JSONDecodeError:
            raise RuntimeError(f"{self.path} on GitHub isn't valid. Restore an earlier version from its History page.")
        return data, body.get("sha")

    def load(self) -> Dict[str, Any]:
        self.last_error = None
        try:
            return self._read()[0]
        except RuntimeError as exc:
            self.last_error = str(exc)
        except requests.exceptions.RequestException as exc:
            self.last_error = f"Couldn't reach GitHub ({exc.__class__.__name__})."
        return {}

    def save(self, changes: Dict[str, Any], message: str = "Update") -> Dict[str, Any]:
        """Applies {key: value, or None to delete}. Re-reads first, so two open tabs don't overwrite each other."""
        for _ in range(3):
            data, sha = self._read()
            for k, v in changes.items():
                if v is None:
                    data.pop(k, None)
                else:
                    data[k] = v
            text = json.dumps(data, indent=1, sort_keys=True)
            if not self.permanent:
                with open(self.local_path + ".tmp", "w", encoding="utf-8") as fh:
                    fh.write(text)
                os.replace(self.local_path + ".tmp", self.local_path)
                return data
            body = {"message": message, "branch": self.branch, "content": base64.b64encode(text.encode()).decode()}
            if sha:
                body["sha"] = sha
            r = requests.put(self._url(), headers=self._headers(), json=body, timeout=15)
            if r.status_code in (200, 201):
                return data
            if r.status_code not in (409, 422):
                raise RuntimeError(self._describe(r.status_code))
        raise RuntimeError("GitHub was busy. Try again.")
