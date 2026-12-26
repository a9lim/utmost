//! Test bench for standard universal Turing machines.
//!
//! The record machines do not simulate Turing machines directly: they
//! interpret a tag-like system whose table is written on their tape (bi-tag
//! systems for the four Neary-Woods machines, 2-tag systems for Rogozhin's and
//! Kudlek and Rogozhin's). This
//! module holds those intermediate models with total simulators, the
//! reductions from a binary Turing machine to each of them, the per-machine
//! tape encoders, and an end-to-end check that a universal machine on an
//! encoded tape passes through the intermediate system's configurations and
//! halts exactly when the source machine does.

pub mod bench;
pub mod bitag;
pub mod cli;
pub mod clockwise;
pub mod neary_woods;
pub mod nested;
pub mod rogozhin;
pub mod sim;
pub mod tag;
pub mod tag_to_bitag;
