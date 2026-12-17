# Contributing

## Dialects

A SQL dialect reaches code as a trait object. A dialect type parameter is allowed only on a function whose body converts it to that object, because Rust compiles a generic item again in every crate that names a concrete dialect and stable rustc keeps every copy (rust-lang/rust#14527).
