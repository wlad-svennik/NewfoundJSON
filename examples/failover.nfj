THEN = {[$f, $g]: {x: <$g> <$f> x}};

ORIGIN = {
  "lon": "https://lon.example.com",
  "fra": "https://fra.example.com",
  "dub": "https://dub.example.com"
};

NO_LON = {"lon": "fra", r: r};
NO_FRA = {"fra": "dub", r: r};

PROXY = {$resolve: {
  "/orders":  <$resolve> "lon",
  "/returns": <$resolve> "lon",
  "/search":  <$resolve> "fra",
  "/images":  <$resolve> "dub"
}};

{
  "normal":     <PROXY> ORIGIN,
  "londonDown": <PROXY> (NO_LON <THEN> ORIGIN),
  "bothDown":   <PROXY> (NO_LON <THEN> NO_FRA <THEN> ORIGIN)
}
