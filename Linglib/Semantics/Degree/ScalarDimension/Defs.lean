module

public import Mathlib.Tactic.DeriveFintype
public import Linglib.Semantics.Degree.Boundedness.Defs
public import Linglib.Semantics.Quantity.Dimension

/-!
# Scalar dimensions

`ScalarDimension` lists the dimensions along which gradable adjectives and degree achievements
measure, such as height, temperature and fullness. A dimension has the shape of its scale and, when
it is a dimension of physical measurement, the physical dimension its degrees are measured in.
Evaluative and psychological scales have none.

## Main definitions

* `ScalarDimension`: the dimensions of measurement.
* `ScalarDimension.boundedness`: the endpoints of a dimension's scale.
* `ScalarDimension.dimension?`: the physical dimension of a dimension of physical measurement.

## Implementation notes

Speed is a primitive lexical scale although physically a quotient, in line with Bale and Schwarz's
hypothesis that semantic composition has no quantity division.

## References

* [cresswell-1976]
* [kennedy-mcnally-2005]
* [kennedy-2007]
* [lassiter-2017]
* [bale-schwarz-2026]
-/

@[expose] public section

/-- A scalar dimension is what a gradable adjective or a degree achievement measures along. -/
inductive ScalarDimension
  -- Size
  | height | width | length | weight | thickness | depth | speed | strength
  | age | generalSize
  -- Sensory
  | temperature | brightness | volume | taste
  -- Evaluative
  | happiness | cost | price | quality | value | danger | beauty | importance | safety | tragedy
  -- Psychological
  | intelligence | wisdom | expectation | possibility | confidence
  -- State (adjective + deadjectival-verb change dimensions)
  | fullness | wetness | cleanliness | straightness | flatness | openness
  | freedom | tightness | alive | pregnancy | hardness | smoothness | purity
  | cracking | denting | scratching | shattering
  -- Perceptual colour + verb-only scalar-change dimensions
  | color | boiling | corrosion | quantity | unspecified
  deriving DecidableEq, Repr, Fintype, Inhabited, BEq

/-- The shape of a dimension's scale in its increasing direction ([kennedy-mcnally-2005]
    (24)–(27), [kennedy-2007] (33), (49)–(50), (60)). Wetness is lower closed, *wet* taking a
    minimum standard and *dry* a maximum one, straightness upper closed, by *fully straight*
    against *??fully bent*, and fullness closed, by *100% full* and *100% empty*. Possibility is
    lower closed, since nothing is less possible than the impossible ([lassiter-2017] §5.2.3), so
    *possible* takes a minimum standard and *impossible* a maximum one, as *wet* and *dry* do;
    whether it also has a maximum turns on the disputed identity of its scale with that of
    *likely*. The negative member of an antonym pair measures on the dual scale. The definition is
    reducible, so that order instances on the degrees of a dimension see through it. -/
abbrev ScalarDimension.boundedness : ScalarDimension → Boundedness
  | .openness | .cracking | .denting | .scratching | .boiling
  | .alive | .freedom | .fullness | .shattering | .tightness | .pregnancy => .closed
  | .straightness | .flatness | .cleanliness | .purity | .smoothness | .safety
  | .confidence => .upperClosed
  | .wetness | .possibility => .lowerClosed
  | .height | .width | .length | .weight | .thickness | .depth | .speed
  | .strength | .age | .generalSize | .temperature | .brightness | .volume | .taste
  | .happiness | .cost | .price | .quality | .value | .danger | .beauty | .tragedy
  | .importance | .intelligence | .wisdom | .expectation
  | .hardness | .color | .corrosion | .quantity
  | .unspecified => .open_

/-! ### Bridges to the physical quantity algebra -/

/-- The physical dimension a scalar dimension is measured in, if any. Spatial scales are
    measured in length, weight in mass, age in time and temperature in thermodynamic temperature;
    quantity counts, so it has dimension `1`; and *fast* lexicalizes speed, the quotient of length
    by time, as a primitive scale. Evaluative, psychological and state scales, which reject ratio
    measure phrases, have none. -/
def ScalarDimension.dimension? : ScalarDimension → Option QuantityDimension
  | .height | .width | .length | .depth | .thickness => some (.of .length)
  | .weight => some (.of .mass)
  | .age => some (.of .time)
  | .temperature => some (.of .thermodynamicTemperature)
  | .quantity => some 1
  | .speed => some .speed
  | _ => none
