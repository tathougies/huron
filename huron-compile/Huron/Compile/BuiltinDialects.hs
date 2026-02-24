module Huron.Compile.BuiltinDialects where

import Huron.Meta.TH

$(includeDialect "arrow.dialect"
  [ defineDialect, deriveDialect ])
