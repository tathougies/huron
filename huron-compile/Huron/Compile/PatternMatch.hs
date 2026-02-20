-- | Pattern matching infrastructure
--
-- Pattern matching proceeds as a forward data-flow analysis
--
-- Each operation is annotated with a set of pattern 'instances' that match it
--
-- Each operation is then visited with all pattern matches of its
-- inputs. The operation attempts to fuse sub-patterns. If this
-- results in a full pattern match, then the op is annotated as having
-- matched the pattern.
--
-- For rewriting, we first have to choose a non-overlapping cover of
-- the matched set. once those patterns are chosen, then we rewrite.
module Huron.Compile.PatternMatch where

