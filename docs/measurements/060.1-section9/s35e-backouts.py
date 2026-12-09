#!/usr/bin/env python3
"""077 S3.5e (WI-20261127-DAPCN with WI-20261127-V69PS; 060.1 §9) — the back-out switches of "no type
is read off a value". The record is docs/design/077-s3-domains-by-head-and-typed-facts.md, "S3.5e —
built"; the rows each switch fails are written at the rows' sites, and at the head of
rustland/anthill-core/tests/include/wi_dapcn_s35e_no_type_off_a_value_test.rs.

    python3 -I docs/measurements/060.1-section9/s35e-backouts.py KEY   # apply one switch
    python3 -I docs/measurements/060.1-section9/s35e-backouts.py restore   # take every switch out
    python3 -I docs/measurements/060.1-section9/s35e-backouts.py check     # fail if one is in

Each switch is a list of (file, text, switched text) edits, applied only where the text occurs
exactly once. `s35e-backouts.sh` runs `wi_tests` under each, and restores first and after.

The deletions, each switched back to the read it deleted:
  R0  a fill passed nothing reads its bound off the value again (`lower_apply_domain`'s fault).
  R1  the `domain` builtin binds the bound's variables to the value's type again.
  R2  the typed-head conform binds them again, into σ.
  R3  a derived condition at a type nothing pinned reads it off the value again (question 8 (a)).
  R4  the rewriter binds a bound's variables off a value no typing stamped (582, 8dxvk).
  Q8  a derived condition at a type nothing pinned answers nothing, and waits (question 8 (a)'s
      answer taken out, R3's read not put back).
  R6  a law a proof uses is instantiated at the type read off its match again.

What S3.5e added to keep the programs the reads served, each switched off:
  FB  the types a law's own typing fixed for its bounds' variables, read by the rewriter.
  LP  a law's `SortDomain` reads bound at the type its variable was instantiated at.
  AS  an argument's place in a proof's goal takes the type the call gave the argument.
  CD  a proof's goal takes the fixed types of the conjunct it was built from (`clause_goal`).
  OT  the conjunct the signature typed takes the fixed types of the copy it typed (op_bodies).
  UN  a name the caller binds is held out of the goal's instance pairing.
  GC  a proof meets Γ at the values of its goal's closed calls.
  TD  a type test that holds by the type the typer gave its operand holds in a proof.
  MG  a goal's columns are at what its callee's guards say there (question 9 (a)), wholly.
  ML  ... not read again once the clause's other positions are (a carrier fixed later).
  UB  the routing refuses an unbuilt guard of a goal the typing refused, again.
"""
import pathlib
import sys

K = pathlib.Path(__file__).resolve().parents[3] / 'rustland' / 'anthill-core' / 'src' / 'kb'
RES = K / 'resolve.rs'
VT = K / 'typing' / 'value_type.rs'
EF = K / 'typing' / 'effects.rs'
RC = K / 'typing' / 'rule_constraints.rs'

R0_FAULT = """                    _ => {
                        let at = scratch.as_ref().unwrap_or(subst);
                        let (ty, value) = (self.reify_value(&bound, at), self.reify_value(&x, at));
                        // A bare variable prints as `?_`, which names nothing the program wrote.
                        let named = (!self.value_is_unbound_var(&ty))
                            .then(|| crate::persistence::print::TermPrinter::new(self).print_value(&ty));
                        let printer = crate::persistence::print::TermPrinter::new(self);
                        return ApplyDomainLowering::Error(format!(
                            "apply_domain: the type{} of a typed column is open where its value \\
                             `{}` is filled: no citation passed it, and nothing in the clause \\
                             fixed it",
                            named.map(|ty| format!(" `{ty}`")).unwrap_or_default(),
                            printer.print_value(&value),
                        ));
                    }
"""
R0_READ = """                    _ => {
                        let at = scratch.as_ref().unwrap_or(subst);
                        match super::typing::pin_bound_from_value_open(self, at, &x, &bound) {
                            super::typing::TypeBoundPin::Pinned { pin: p } => {
                                let mut s = Substitution::with_parent(at.clone());
                                for (v, val) in p.bindings.iter() {
                                    s.bind_value(self, *v, val.clone());
                                }
                                self.reify_value(&bound, &s)
                            }
                            _ => bound,
                        }
                    }
"""
R3_HOLDS = """        if let (DomainEvidence::NotYet(Some(_)), 2) = (&read, pos_arity) {
            if self
                .walk_arg(goal.pos_arg(self, 1), scratch)
                .is_some_and(|x| !self.value_is_unbound_var(&x))
            {
                return ApplyDomainLowering::Holds { pin };
            }
        }
"""
R3_READ = """        if let (DomainEvidence::NotYet(Some(var)), 2) = (&read, pos_arity) {
            let var = *var;
            let bound_x = self
                .walk_arg(goal.pos_arg(self, 1), scratch)
                .filter(|x| !self.value_is_unbound_var(x));
            if let Some(ty) = bound_x.and_then(|x| super::typing::value_type_open(self, scratch, &x)) {
                let mut p = Substitution::new();
                p.bind_value(self, var, ty.clone());
                read = self.domain_evidence(ty, scratch);
                pin = Some(p);
            }
        }
"""
R6_STAMP = """        let Some(ty) = (match &matched {
            Value::Node(occ) => occ.inferred_type(),
            _ => None,
        }) else {
            continue;
        };
"""
LP_TEXT = """    if let Some(fd) = find_dictionary_symbol(kb) {
        let body: Vec<Rc<NodeOccurrence>> = kb.rule_body_nodes(rid).to_vec();
"""
SWITCHES = {
    'R0': [(RES, R0_FAULT, R0_READ)],
    'R1': [(RES, "                let joins = self.type_variable_joins(&pin);\n",
            "                let joins = pin;\n")],
    'R2': [(RES, "                        let joins = self.type_variable_joins(&p);\n",
            "                        let joins = p;\n")],
    'R3': [(RES, "        let read = self.domain_evidence(evidence, scratch);\n",
            "        let mut read = self.domain_evidence(evidence, scratch);\n"),
           (RES, R3_HOLDS, R3_READ)],
    'Q8': [(RES, "                .is_some_and(|x| !self.value_is_unbound_var(&x))\n            {\n                return ApplyDomainLowering::Holds { pin };\n",
            "                .is_some_and(|x| false && !self.value_is_unbound_var(&x))\n            {\n                return ApplyDomainLowering::Holds { pin };\n")],
    'R4': [(VT, "                if !stamped && pin.iter().any(|(_, value)| !kb.value_is_unbound_var(value)) {\n",
            "                if false && !stamped && pin.iter().any(|(_, value)| !kb.value_is_unbound_var(value)) {\n")],
    'R6': [(VT, R6_STAMP, "        let ty = value_type_term(kb, &Substitution::new(), &matched);\n")],
    'FB': [(VT, "    for (slot, ty) in kb.rule_fixed_bound_types(rid).to_vec() {\n",
            "    for (slot, ty) in kb.rule_fixed_bound_types(rid).to_vec().into_iter().filter(|_| false) {\n")],
    'LP': [(VT, LP_TEXT, LP_TEXT.replace("find_dictionary_symbol(kb) {", "find_dictionary_symbol(kb).filter(|_| false) {"))],
    'AS': [(EF, "                if let Some(ty) = arg.inferred_type().filter(|_| !Rc::ptr_eq(w, t)) {\n",
            "                if let Some(ty) = arg.inferred_type().filter(|_| false && !Rc::ptr_eq(w, t)) {\n")],
    'CD': [(EF, "        carry_determined_types(kb, typed, &goal);\n",
            "        // S3.5e back-out: carry_determined_types(kb, typed, &goal);\n")],
    'OT': [(K / 'typing' / 'op_bodies.rs', "                carry_determined_types(kb, &copy, &call);\n",
            "                // S3.5e back-out: carry_determined_types(kb, &copy, &call);\n")],
    'UN': [(EF, "            .filter(|(_, arg)| is_a_name_the_caller_binds(kb, arg))\n",
            "            .filter(|(_, arg)| false && is_a_name_the_caller_binds(kb, arg))\n")],
    'GC': [(RES, "        if !found.is_empty() || self.config.gamma.is_none() {\n",
            "        if true || !found.is_empty() || self.config.gamma.is_none() {\n")],
    'TD': [(RES, "                    && kb.domain_holds_by_the_operands_type(&goal_val, &frame_subst)\n",
            "                    && false && kb.domain_holds_by_the_operands_type(&goal_val, &frame_subst)\n")],
    'MG': [(RC, "    let mut misfits = Vec::new();\n    let name = kb.intern(\"guard_element\");\n",
            "    let mut misfits = Vec::new();\n    if true {\n        return misfits;\n    }\n"
            "    let name = kb.intern(\"guard_element\");\n")],
    'ML': [(RC, "            disagreements.extend(meet_guard_elements(kb, st, &cited));\n",
            "            // S3.5e back-out: disagreements.extend(meet_guard_elements(kb, st, &cited));\n")],
    'UB': [(K / 'typing' / 'rule_goal_routes.rs',
            "        GuardRoute::Unbuilt(spec, why) if !refused_load && !typing_refused => Some((*spec, why.clone())),\n",
            "        GuardRoute::Unbuilt(spec, why) if !refused_load && (!typing_refused || true) => Some((*spec, why.clone())),\n")],
}


def apply(key):
    for path, text, switched in SWITCHES[key]:
        s = path.read_text()
        assert s.count(text) == 1, (key, path.name, s.count(text))
        path.write_text(s.replace(text, switched))


def restore():
    for key, edits in SWITCHES.items():
        for path, text, switched in edits:
            s = path.read_text()
            if s.count(switched) == 1 and s.count(text) == 0:
                path.write_text(s.replace(switched, text))
                print('restored', key)


def check():
    left = []
    for key, edits in SWITCHES.items():
        for path, text, switched in edits:
            s = path.read_text()
            if switched in s or s.count(text) != 1:
                left.append(key)
    if left:
        sys.exit(f'switches left in the sources, or a switched text moved: {sorted(set(left))}')
    print('no switch in the sources')


if __name__ == '__main__':
    arg = sys.argv[1] if len(sys.argv) > 1 else ''
    if arg == 'restore':
        restore()
    elif arg == 'check':
        check()
    elif arg in SWITCHES:
        apply(arg)
        print('applied', arg)
    else:
        sys.exit(__doc__)
