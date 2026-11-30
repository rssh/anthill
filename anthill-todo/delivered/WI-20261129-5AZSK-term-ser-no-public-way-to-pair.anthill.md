## Attributes

- id: WI-20261129-5AZSK-term-ser-no-public-way-to-pair
- created: 2026-11-29T13:35:21Z

- status: Delivered
- status_agent: claude
- status_at: 2026-11-30T14:30:17Z

- acceptance: cargo-test

## Description

term_ser: no public way to pair a provider's value with its dictionary at a sort with abstract values
WHO NEEDS IT. anthill-traces (private) generates arbitrary values of a spec's operation parameters and states (QuickCheck-style, carrier-neutral Values) and writes them in traces that its reader reads back through decode_value with SpecValues::Instances. A value at a sort with abstract values (proposal 073 §2: a spec Sp provided by sorts Car and Van, which have constructors) must be the pair Instance(dict, value): the reader reads it so, and a call at Sp takes nothing else. The generator draws a provider's value (car(n: 1)) and needs its pair.
WHAT HAPPENS. MEASURED 2026-11-29 through anthill-traces' test binary on 70f12d945. With `operation one(x: Sp) -> Int64 = Sp.size(x)` and Car's `size` answering 40: Interpreter::call of `one` with car(n: 1) built as a Value::Entity is refused, whether the argument is HostValue::typed at Sp or untyped: 'a value at the abstract type `probe.Sp` holds no instance (got Entity, running `probe.one`): the place that made it did not pair it with its dictionary'. With the term decode_value reads from {"car": 1} at Sp it answers 40. READ at 70f12d945: the decoder pairs through typing::instance_dictionary_of_read_value (kb/typing/rule_goal_routes.rs:1021), re-exported pub(crate) (kb/typing.rs:204); Interpreter::make_instance is pub(crate) (eval/instance.rs:23). Not found a public route: a grep of `pub fn` names holding instance / dictionar / pack over anthill-core/src (dictionary_at_selection answers a selection's ResolvedRequiresNode, not a value's dictionary), kb::typing's `pub use` list, and term_ser's public functions.
WHAT WAS TRIED. Encoding the drawn value at Sp and decoding the JSON with SpecValues::Instances gives the pair. That is a JSON round trip per value, the codec used as a constructor, which anthill-traces does not build on.
WHAT IS ASKED. A public function that pairs a value with its dictionary at a type headed by a sort with abstract values, on either carrier: the value and the place's type in, Instance(dict, value) out as a Value, the term decode_value builds for the same value, refused as the decoder refuses (NoInstance with its reason). One pairing: the decoder's own pairing goes through it. Its name, its module and whether it returns the pair or the dictionary are anthill's to choose.
DONE WHEN. (1) For Sp provided by Car and Van: the pair of car(n: 1) at Sp is structurally equal to the term decode_value reads from {"car": {"n": 1}}, and a call of an operation at Sp takes it and answers Car's; (2) the same for van(n: 2) and Van; (3) a value inside a field typed List[T = Sp] is paired element by element as decode_value pairs it; (4) refusals, each named: a provider's value at an application its provision does not answer at (Bike provides Sk[T = String], at Sk[T = Int64]), a type that is no sort with abstract values, a value that is a pair already; (5) a row for each, the back-out measured and said at the rows; (6) the codec's existing rows pass.

## Changes

### 2026-11-30T11:25:19Z — feedback — user

ACCEPTANCE REVISED (decided with the user 2026-11-30, reviewing PR #7): DONE WHEN (4) drops two of its refusals, 'a type that is no sort with abstract values' and 'a value that is a pair already'. The public function is term_ser::as_instance (not instance_of): it walks the value at its type and pairs every place in it typed by a sort with abstract values, each by the decoder's own step, so a type that is no such sort is walked, its inner places paired (Fleet(xs: [car, van]) at Fleet), not refused; and a pair given in the value, at the top or inside, is kept as it was made (its dictionary may hold what was chosen where it was made), held to the dictionary its place builds in its provider and how many requirements it answers, refused where they differ, not refused for being a pair. Refusals name the place (ValueError, not ValueProblem). (4) now reads: a provider at another application (bike at Sk[T = Int64]: UnknownConstructor, as the reader refuses it); a pair whose dictionary is not its place's (NoInstance); and what decode_value refuses in the same value's spelling, at the same path. (3) holds more widely: a value's places are paired at any depth, a provider's own fields among them. Code: f5810f59e.

