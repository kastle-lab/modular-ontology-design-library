# Vulnerability Assessment Record

## Introduction and Motivation

This document serves as an example of the MODL Record pattern, specifically using software
vulnerability assessments to demonstrate how to apply the template.  Multiple sources may report on
the same vulnerability, sometimes with differing or conflicting information.  The Record pattern
allows these different reports to be represented as distinct records associated with the same
vulnerability, preserving their respective information without conflating it.

## Schema Diagrams

### Original Record Pattern

![MODL Record pattern](../figures/record-pattern-reference.svg)

[Original MODL Record pattern](../../modl/record/)

### Instantiated Vulnerability Assessment Record

![Vulnerability Assessment Record schema](../figures/vulnerability-assessment-record.svg)

- [Editable GraphML diagram](../figures/vulnerability-assessment-record.graphml)
- [OWL ontology and example data](./vulnerability-assessment-record.owl)

## Pattern Instantiation

### Class Mapping

Using the original MODL Record pattern as a template, the following mappings were made:

| Original Class | Instantiated Class |
| --- | --- |
| `Record` | `VulnerabilityRecord` |
| `EventRecord` | `VulnerabilityAnalysisRecord` |
| `RecordType` | `VulnerabilityRecordType` |
| `TemporalExtent` | `TemporalExtent` |
| `EntityWithProvenance` | `EntityWithProvenance` |

The range of `records` was specialized from `owl:Thing` to `SoftwareVulnerability`, while all four
original object properties retain their names.

### Domain-Specific Extensions

There were also some additions and strengthened restrictions for this example:

- Each record describes exactly one vulnerability.
  - Unambiguously associate reported information with its subject.
- `hasVulnerabilityIdentifier` associates each vulnerability with exactly one string identifier.
- `hasCVSSBaseScore` represents the reported severity score as a decimal value between 0 and 10, and
  exactly one score is required for each CVSS 3.1 base assessment record.
- `hasDateTime` provides a minimal temporal representation as exactly one `xsd:dateTime` value per
  temporal extent.
- `Agent` and `attributedTo` identify the source responsible for a record, with at least one
  responsible agent per record.
- Disjointness axioms ensure that records cannot also be vulnerabilities, record types, or temporal
  extents.
- Technical analysis records are automatically classified according to their record types.

### Provenance Adaptation

The original pattern requires every `Record` to derive from an `EventRecord`.  Because `EventRecord`
is a subclass of `Record`, it inherits that requirement.  This becomes an issue because the original
axioms do not permit a record with an explicitly absent derivation provenance.  This requirement
prevents the representation of an independently originating record with no preceding source record.

The original axioms in question are:

$$ \mathsf{Record} \sqsubseteq {\geq}1\,\mathsf{wasDerivedFrom}.\mathsf{EventRecord} $$

$$ \mathsf{EventRecord} \sqsubseteq \mathsf{Record} $$

This leads to the consequence of:

$$ \mathsf{EventRecord} \sqsubseteq {\geq}1\,\mathsf{wasDerivedFrom}.\mathsf{EventRecord} $$

These can be found in the [original document
here](https://github.com/kastle-lab/modular-ontology-design-library/blob/master/modl/record/record.owl).

This has important implications.

- A finite, terminating acyclic derivation chain cannot satisfy this requirement.
- Cyclic or self-referential derivation relationships are not prohibited.
- As a result, the original pattern is not inherently inconsistent, but it's not suitable for
  representing independently originating records that explicitly have no derivation sources.

We adapted the axiom to avoid this issue.  Specifically, the unconditional requirement was replaced
by one scoped to records of the `CVSS31BaseAssessment` type.

$$ \begin{aligned} &\mathsf{VulnerabilityRecord}\\
&\quad \sqcap \exists\mathsf{hasRecordType}. \{\mathsf{CVSS31BaseAssessment}\}\\
&\sqsubseteq \exists\mathsf{wasDerivedFrom}. \mathsf{VulnerabilityAnalysisRecord} \end{aligned} $$

This adapted axiom has some practical consequences.

- Technical analysis records may exist without preceding derivation sources.
- CVSS assessment records must still derive from at least one technical analysis record.

There were a few other small changes too.

- The original pattern uses scoped restrictions on `hasRecordType` and does not specify a global
  range for `wasDerivedFrom`.
  - This instantiated module uses global property ranges and, where appropriate, global domains.
- The original `hasRecordType` domain-like axiom uses `Record` as its filler rather than
  `RecordType`.
  - This example uses an explicit domain of `VulnerabilityRecord` and range of
    `VulnerabilityRecordType`.
