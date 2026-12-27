//! Where the program runs, and who started it.
//!
//! These are courtesies to honest users. Whoever wants to can hide every sign.

use crate::{Failure, Result};
use node::rules::sha3;
use std::collections::BTreeMap;
use std::io::IsTerminal;
use std::path::PathBuf;
use wallet::file::to_hex;

/// Set by CI systems and hosted development machines, and by the sandboxes of AI providers. Not
/// `IS_SANDBOX` or `CODEX_CI`, which people and agents also set on their own computers.
const NO_MINING: [&str; 12] = [
    "CI",
    "GITHUB_ACTIONS",
    "CODESPACES",
    "CLAUDE_CODE_REMOTE",
    "E2B_SANDBOX",
    "MODAL_TASK_ID",
    "GITPOD_WORKSPACE_ID",
    "REPL_ID",
    "COLAB_RELEASE_TAG",
    "COLAB_GPU",
    "KAGGLE_KERNEL_RUN_TYPE",
    "KAGGLE_URL_BASE",
];

/// Set by AI agents in the commands that they run.
const AGENTS: [&str; 21] = [
    "AI_AGENT",
    "AMP_CURRENT_THREAD_ID",
    "ANTIGRAVITY_AGENT",
    "AUGMENT_AGENT",
    "CLAUDECODE",
    "CLAUDE_CODE_CHILD_SESSION",
    "CLINE_ACTIVE",
    "CODEX_CI",
    "CODEX_SANDBOX",
    "CODEX_THREAD_ID",
    "COPILOT_AGENT",
    "COPILOT_CLI",
    "CRUSH",
    "CURSOR_AGENT",
    "GEMINI_CLI",
    "GOOSE_TERMINAL",
    "KILO",
    "OPENCODE",
    "PI_CODING_AGENT",
    "QWEN_CODE",
    "ROO_ACTIVE",
];

/// What the maker's fields of a virtual computer say on a cloud: file, text in it, name.
const CLOUDS: [(&str, &str, &str); 18] = [
    ("sys_vendor", "amazon ec2", "AWS"),
    ("bios_vendor", "amazon ec2", "AWS"),
    ("bios_version", "amazon", "AWS"),
    ("product_name", "google compute engine", "Google Cloud"),
    (
        "chassis_asset_tag",
        "7783-7084-3265-9085-8269-3286-77",
        "Azure",
    ),
    ("chassis_asset_tag", "oraclecloud.com", "Oracle Cloud"),
    ("sys_vendor", "alibaba cloud", "Alibaba Cloud"),
    ("product_name", "alibaba cloud", "Alibaba Cloud"),
    ("sys_vendor", "digitalocean", "DigitalOcean"),
    ("sys_vendor", "hetzner", "Hetzner"),
    ("sys_vendor", "vultr", "Vultr"),
    ("sys_vendor", "linode", "Linode"),
    ("sys_vendor", "akamai", "Linode"),
    ("sys_vendor", "scaleway", "Scaleway"),
    ("sys_vendor", "ovh", "OVH"),
    ("sys_vendor", "tencent", "Tencent Cloud"),
    ("sys_vendor", "openstack", "an OpenStack cloud"),
    ("product_name", "openstack", "an OpenStack cloud"),
];

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Host {
    /// No sign of a cloud.
    Own,
    /// A cloud. The owner has to confirm that the provider allows mining.
    Cloud(String),
    /// CI or a sandbox, where nobody may mine. Names the variable.
    NoMining(&'static str),
}

/// What the program can see of the computer. Tests make their own.
#[derive(Clone, Debug)]
pub struct Computer {
    pub variables: BTreeMap<String, String>,
    /// `/`, where `sys`, `etc` and `run` are.
    pub root: PathBuf,
    /// Whether a person can read and type here.
    pub terminal: bool,
}

impl Computer {
    pub fn this() -> Self {
        let variables = std::env::vars_os().map(|(name, value)| {
            let text = |s: std::ffi::OsString| s.to_string_lossy().into_owned();
            (text(name), text(value))
        });
        Computer {
            variables: variables.collect(),
            root: "/".into(),
            terminal: std::io::stdin().is_terminal() && std::io::stdout().is_terminal(),
        }
    }

    fn is_set(&self, name: &str) -> bool {
        let value = self.variables.get(name).map(|value| value.to_lowercase());
        value.is_some_and(|value| !matches!(value.as_str(), "" | "0" | "false"))
    }

    fn text(&self, path: &str) -> String {
        let text = std::fs::read(self.root.join(path)).unwrap_or_default();
        String::from_utf8_lossy(&text).trim().to_lowercase()
    }

    /// The variable that shows that an AI agent runs this command.
    pub fn agent(&self) -> Option<&'static str> {
        AGENTS.into_iter().find(|name| self.is_set(name))
    }

    pub fn host(&self) -> Host {
        if let Some(name) = NO_MINING.into_iter().find(|name| self.is_set(name)) {
            return Host::NoMining(name);
        }
        let known = CLOUDS.into_iter().find(|(file, part, _)| {
            self.text(&format!("sys/class/dmi/id/{file}"))
                .contains(part)
        });
        if let Some((_, _, name)) = known {
            return Host::Cloud(name.into());
        }
        // Installers of home servers use cloud-init too, without a cloud.
        match self.text("run/cloud-init/cloud-id").as_str() {
            "" | "none" | "nocloud" | "lxd" => Host::Own,
            name => Host::Cloud(name.into()),
        }
    }

    /// A name for this computer, so that a copied permission is not valid on another one. The
    /// system's own ID stays secret, as its documentation asks.
    pub fn id(&self) -> Result<String> {
        let id = self.text("etc/machine-id");
        if id.len() < 32 {
            let message = "this computer has no /etc/machine-id. The program is for Linux so far";
            return Err(Failure::new("unknown_computer", message));
        }
        let id = format!("continuon-mine computer {id}");
        Ok(to_hex(&sha3(b'm', id.as_bytes())))
    }
}
